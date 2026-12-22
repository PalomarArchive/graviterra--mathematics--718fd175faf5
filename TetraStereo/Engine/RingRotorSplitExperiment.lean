module

public import TetraStereo.Engine.RingRotorSplitNoise
public import TetraStereo.Engine.RingRotorSplitCost

@[expose] public section

/-!
# The finite position experiment

For a finite deterministic schedule of (ratio, normalized displacement variance)
pairs, draw two independent standard innovations per step. Zero padding lets all
horizons use a common record space. The recursive change of measure is exact,
including when some or all of the added variances are zero.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory ProbabilityTheory Set Bridge
open scoped ENNReal NNReal

abbrev Bath := ℕ → ℝ × ℝ
abbrev Record := ℕ → ℝ
abbrev Schedule := List (ℝ × ℝ)
def valid (xs : Schedule) := ∀ p ∈ xs, 0 ≤ p.2

def push {T : Type} (x : T) (xs : ℕ → T) : ℕ → T
  | 0 => x
  | n+1 => xs n

def rest {T : Type} (xs : ℕ → T) := fun i => xs (i+1)
def join (p : (ℝ × ℝ) × Bath) : Bath := push p.1 p.2

@[fun_prop] theorem push_meas {T A : Type} [MeasurableSpace T] [MeasurableSpace A]
    {f : A → T} {g : A → ℕ → T} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p => push (f p) (g p)) := by
  apply Measurable.of_eval
  rintro (_|n)
  · exact hf
  · exact (measurable_pi_apply n).comp hg

@[fun_prop] theorem rest_meas {T : Type} [MeasurableSpace T] :
    Measurable (rest (T := T)) := Measurable.of_eval (fun n => measurable_pi_apply (n+1))

@[fun_prop] theorem join_meas : Measurable join := push_meas measurable_fst measurable_snd

def bath : ℕ → Measure Bath
  | 0 => Measure.dirac 0
  | n+1 => ((normal.prod normal).prod (bath n)).map join

instance bath_prob (n : ℕ) : IsProbabilityMeasure (bath n) := by
  induction n with
  | zero => rw [bath]; infer_instance
  | succ n ih =>
    rw [bath]
    infer_instance

def β (a e r x : ℝ) := (a*e-r)/(1+e+e*x)
def k (a e r x : ℝ) := (r+a+r*x)/(1+e+e*x)
def z (a e r x : ℝ) := a - β a e r x
def w (a e r x : ℝ) := Real.sqrt e * k a e r x

variable {a e r x : ℝ}

theorem first (he : 0 ≤ e) (hx : 0 ≤ x) :
    z a e r x + Real.sqrt e * w a e r x = r+a := by
  have hd : 0 < 1+e+e*x := by positivity
  unfold w z k β
  rw [← mul_assoc, ← sq, Real.sq_sqrt he]
  field_simp
  ring

theorem second (he : 0 ≤ e) (hx : 0 ≤ x) :
    k a e r x + β a e r x * x = z a e r x := by
  have hd : 0 < 1+e+e*x := by positivity
  unfold z k β
  field_simp
  ring

theorem sensitivity (he : 0 ≤ e) (hx : 0 ≤ x) :
    k a e r x * (r+a) + β a e r x * x * a = step a e r x := by
  have hd : 0 < 1+e+e*x := by positivity
  unfold k β step
  field_simp
  ring

theorem energy (he : 0 ≤ e) (hx : 0 ≤ x) :
    z a e r x ^ 2 + w a e r x ^ 2 + β a e r x ^ 2*x = step a e r x := by
  rw [← sensitivity he hx, ← first (a := a) (r := r) he hx]
  have hh := second (a := a) (r := r) he hx
  unfold w
  rw [eq_sub_of_add_eq hh]
  unfold z
  ring

def read (a : ℝ) : Schedule → ℝ → Bath → Record
  | [], _, _ => 0
  | (r,e)::xs, d, ω =>
    push ((r+a)*d + (ω 0).1 + Real.sqrt e*(ω 0).2)
      (read a xs (a*d+(ω 0).1) (rest ω))

def score (a : ℝ) : Schedule → Record → ℝ
  | [], _ => 0
  | (r,e)::xs, y => k a e r (precision a xs) * y 0 +
    β a e r (precision a xs) * score a xs (rest y)

def linear (a : ℝ) : Schedule → Bath → ℝ
  | [], _ => 0
  | (r,e)::xs, ω => 1 * (z a e r (precision a xs)*(ω 0).1 +
    w a e r (precision a xs)*(ω 0).2) + β a e r (precision a xs) * linear a xs (rest ω)

def shift (a : ℝ) : Schedule → ℝ → Bath → Bath
  | [], _, ω => ω
  | (r,e)::xs, d, ω =>
    push (z a e r (precision a xs)*d + (ω 0).1, w a e r (precision a xs)*d + (ω 0).2)
      (shift a xs (β a e r (precision a xs)*d) (rest ω))

@[fun_prop] theorem read_joint (a : ℝ) (xs : Schedule) :
    Measurable (fun p : ℝ × Bath => read a xs p.1 p.2) := by
  induction xs with
  | nil => exact measurable_const
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    simp only [read]
    exact push_meas (by fun_prop) (ih.comp (f := fun p : ℝ × Bath =>
      (a*p.1+(p.2 0).1, rest p.2)) (by fun_prop))

@[fun_prop] theorem read_meas (a : ℝ) (xs : Schedule) (d : ℝ) :
    Measurable (read a xs d) :=
  (read_joint a xs).comp (f := fun ω : Bath => (d,ω)) (by fun_prop)

@[fun_prop] theorem linear_meas (a : ℝ) (xs : Schedule) : Measurable (linear a xs) := by
  induction xs with
  | nil => exact measurable_const
  | cons p xs ih => rcases p with ⟨r,e⟩; rw [show linear a ((r,e)::xs) = fun ω => 1*(z a e r (precision a xs)*(ω 0).1 + w a e r (precision a xs)*(ω 0).2) + β a e r (precision a xs)*linear a xs (rest ω) from rfl]; fun_prop

@[fun_prop] theorem score_meas (a : ℝ) (xs : Schedule) : Measurable (score a xs) := by
  induction xs with
  | nil => exact measurable_const
  | cons p xs ih => rcases p with ⟨r,e⟩; rw [show score a ((r,e)::xs) = fun y => k a e r (precision a xs)*y 0 + β a e r (precision a xs)*score a xs (rest y) from rfl]; fun_prop

@[fun_prop] theorem shift_meas (a : ℝ) (xs : Schedule) (d : ℝ) : Measurable (shift a xs d) := by
  induction xs generalizing d with
  | nil => exact measurable_id
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    change Measurable (fun ω => shift a ((r,e)::xs) d ω)
    simp only [shift]
    exact push_meas (by fun_prop) ((ih _).comp rest_meas)


variable {xs : Schedule}
theorem valid.cons (h : valid ((r,e)::xs)) : 0 ≤ e ∧ valid xs :=
  ⟨h _ (List.mem_cons_self ..), fun _ hp => h _ (List.mem_cons_of_mem _ hp)⟩

theorem score_read (h : valid xs) (a d : ℝ) (ω : Bath) :
    score a xs (read a xs d ω) = precision a xs * d + linear a xs ω := by
  induction xs generalizing d ω with
  | nil => simp [score, precision, linear]
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    obtain ⟨he,hx⟩ := h.cons
    have hn := precision_nonneg (a := a) hx
    have hrest (b : ℝ) (y : Record) : rest (push b y) = y := rfl
    rw [read, score, hrest, ih hx, linear, precision, ← sensitivity he hn,
      ← second he hn, w, push]
    ring

theorem read_shift (h : valid xs) (a u d : ℝ) (ω : Bath) :
    read a xs (u+d) ω = read a xs u (shift a xs d ω) := by
  induction xs generalizing u d ω with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    obtain ⟨he,hx⟩ := h.cons
    have hn := precision_nonneg (a := a) hx
    have hrest (b : ℝ × ℝ) (y : Bath) : rest (push b y) = y := rfl
    simp only [shift, read, hrest, push]
    congr 1
    · rw [← first (a := a) (r := r) he hn]
      ring
    · rw [← ih hx]
      unfold z
      ring_nf


def translate (u v d : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  Prod.map (fun x => u*d+x) (fun x => v*d+x)

@[fun_prop] theorem translate_meas (u v d : ℝ) : Measurable (translate u v d) :=
  Measurable.prodMap (by fun_prop) (by fun_prop)

theorem pair_shift (u v d : ℝ) :
    (normal.prod normal).map (translate u v d) = (normal.prod normal).withDensity
      (fun p => tilt d (u^2+v^2) (u*p.1+v*p.2)) := by
  simpa only [mul_one, id_eq, translate] using combine (μ := normal) (ν := normal)
    (s := id) (t := id) (i := 1) (j := 1) (u := u) (v := v) (d := d)
    (F := fun x => u*d+x) (G := fun x => v*d+x)
    (by fun_prop) (by fun_prop) measurable_id measurable_id (gaussian_shift _) (gaussian_shift _)

theorem pair_law (u v : ℝ) :
    (normal.prod normal).map (fun p => u*p.1+v*p.2) =
      gaussianReal 0 (u^2+v^2).toNNReal := by
  simpa only [mul_one, id_eq] using gaussian_combine (μ := normal) (ν := normal)
    measurable_id measurable_id (i := 1) (j := 1) zero_le_one zero_le_one
    (by simp [normal]) (by simp [normal]) u v

theorem shift_bath (h : valid xs) (a d : ℝ) :
    (bath xs.length).map (shift a xs d) = (bath xs.length).withDensity
      (fun ω => tilt d (precision a xs) (linear a xs ω)) := by
  induction xs generalizing d with
  | nil =>
    change (bath 0).map id = _
    simp [linear, precision, tilt]
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    obtain ⟨he,hx⟩ := h.cons
    let j := precision a xs
    let u := z a e r j
    let v := w a e r j
    let b := β a e r j
    have hp := combine (μ := normal.prod normal) (ν := bath xs.length)
      (s := fun p => u*p.1+v*p.2) (t := linear a xs)
      (u := 1) (v := b) (d := d) (i := u^2+v^2) (j := j)
      (translate_meas u v d) (shift_meas a xs (b*d)) (by fun_prop) (linear_meas a xs)
      (by rw [one_mul]; exact pair_shift ..) (ih hx _)
    have hj : 1^2 * (u^2+v^2) + b^2*j = precision a ((r,e)::xs) := by
      rw [one_pow, one_mul, precision]
      exact energy he (precision_nonneg hx)
    rw [hj] at hp
    rw [List.length_cons, bath, Measure.map_map (shift_meas ..) join_meas,
      ← map_density _ join_meas (by fun_prop)]
    have hcomp : shift a ((r,e)::xs) d ∘ join =
        join ∘ Prod.map (translate u v d) (shift a xs (b*d)) := rfl
    rw [hcomp, ← Measure.map_map join_meas
      ((translate_meas ..).prodMap (shift_meas ..)), hp]
    rfl

theorem linear_law (h : valid xs) (a : ℝ) :
    (bath xs.length).map (linear a xs) = gaussianReal 0 (precision a xs).toNNReal := by
  induction xs with
  | nil =>
    rw [List.length_nil, bath, Measure.map_dirac' (linear_meas ..)]
    simp [linear, precision]
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    obtain ⟨he,hx⟩ := h.cons
    let j := precision a xs
    let u := z a e r j
    let v := w a e r j
    let b := β a e r j
    have hp := gaussian_combine (μ := normal.prod normal) (ν := bath xs.length)
      (s := fun p => u*p.1+v*p.2) (t := linear a xs)
      (i := u^2+v^2) (j := j) (by fun_prop) (linear_meas a xs)
      (by positivity) (precision_nonneg hx) (pair_law u v) (ih hx) 1 b
    rw [one_pow, one_mul, show u^2+v^2 + b^2*j = precision a ((r,e)::xs) from
      energy he (precision_nonneg hx)] at hp
    rw [List.length_cons, bath, Measure.map_map (linear_meas ..) join_meas]
    exact hp


def law (a : ℝ) (xs : Schedule) (d : ℝ) : Measure Record :=
  (bath xs.length).map (read a xs d)

instance law_prob (a : ℝ) (xs : Schedule) (d : ℝ) : IsProbabilityMeasure (law a xs d) :=
  by unfold law; infer_instance

/-- An explicit version of the log likelihood and its score, with the exact
Gaussian law of the sufficient statistic. No inverse of a covariance occurs. -/
structure GaussianExperiment {A : Type} [MeasurableSpace A]
    (P : ℝ → Measure A) (s : A → ℝ) (j : ℝ) : Prop where
  nonneg : 0 ≤ j
  meas : Measurable s
  density : ∀ d, P d = (P 0).withDensity (fun y => tilt d j (s y))
  statistic : ∀ d, (P d).map s = gaussianReal (j*d) j.toNNReal

theorem experiment (h : valid xs) (a : ℝ) :
    GaussianExperiment (law a xs) (score a xs) (precision a xs) := by
  refine ⟨precision_nonneg h, score_meas .., ?_, ?_⟩
  · intro d
    unfold law
    have heq : read a xs d = read a xs 0 ∘ shift a xs d := by
      funext ω
      simpa using read_shift h a 0 d ω
    rw [heq, ← Measure.map_map (read_meas ..) (shift_meas ..), shift_bath h,
      ← map_density _ (read_meas ..) (by fun_prop)]
    simp only [score_read h, mul_zero, zero_add]
  · intro d
    unfold law
    rw [Measure.map_map (score_meas ..) (read_meas ..)]
    have heq : score a xs ∘ read a xs d =
        (fun s => precision a xs * d + s) ∘ linear a xs := funext (score_read h a d)
    rw [heq, ← Measure.map_map (by fun_prop) (linear_meas ..), linear_law h,
      gaussianReal_map_const_add, zero_add]

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
variable {P : ℝ → Measure A} {s : A → ℝ} {j : ℝ}

theorem GaussianExperiment.fisher (h : GaussianExperiment P s j) (d : ℝ) :
    ∫ y, (deriv (fun b => Real.log (tilt b j (s y)).toReal) d)^2 ∂P d = j := by
  simp only [(score_deriv j _ d).deriv]
  exact Launch.fisher h.meas h.nonneg (h.statistic d)

/-- It suffices to reconstruct the scalar score. The entire path need
not be invertible. This applies to the triangular force correction. -/
theorem GaussianExperiment.transfer (h : GaussianExperiment P s j)
    {F : A → B} {S : B → ℝ} (hF : Measurable F) (hS : Measurable S)
    (hr : ∀ y, S (F y) = s y) :
    GaussianExperiment (fun d => (P d).map F) S j := by
  refine ⟨h.nonneg, hS, fun d => ?_, fun d => ?_⟩
  · rw [h.density d, ← map_density _ hF (by fun_prop)]
    simp only [hr]
  · rw [Measure.map_map hS hF, show S ∘ F = s from funext hr, h.statistic]

theorem fisher_minimum (h : valid xs) (a d gap : ℝ) :
    IsLeast (feasible a xs gap) ((∫ y, (deriv (fun b =>
      Real.log (tilt b (precision a xs) (score a xs y)).toReal) d)^2 ∂law a xs d) * gap^2) := by
  rw [(experiment h a).fisher d]
  exact matching_minimum a gap h

end TetraStereo.Engine.RingSaddle.Launch
