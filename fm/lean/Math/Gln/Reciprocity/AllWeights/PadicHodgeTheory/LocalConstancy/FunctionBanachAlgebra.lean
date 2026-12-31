import Mathlib

noncomputable section

open UniformSpace

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

structure Evaluation (B W X : Type) [NormedCommRing B] [CommRing W] where
  e : X → W →+* B
  le : ∀ x w, ‖e x w‖ ≤ 1
  nonempty : Nonempty X

namespace Evaluation

variable {B W X : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [CommRing W] (E : Evaluation B W X)

def Pre : Type := Algebra.adjoin B (Set.range (Pi.ringHom E.e))
instance : CommRing E.Pre := inferInstanceAs (CommRing (Algebra.adjoin B (Set.range (Pi.ringHom E.e))))
instance : Algebra B E.Pre := inferInstanceAs (Algebra B (Algebra.adjoin B (Set.range (Pi.ringHom E.e))))
def pre : W →+* E.Pre := (Pi.ringHom E.e).codRestrict (Algebra.adjoin B (Set.range (Pi.ringHom E.e))) fun w => Algebra.subset_adjoin ⟨w, rfl⟩

namespace Fn
section
omit [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B]

def L (s : ℝ) : AddSubgroup E.Pre := AddSubgroup.closure {g | ∃ (b : B) (w : W), ‖b‖ ≤ s ∧ g = b • E.pre w}
def N (f : E.Pre) : ℝ := sInf {s | 0 ≤ s ∧ f ∈ L E s}
def val (x : X) : E.Pre →+* B :=
  (Pi.evalRingHom (fun _ : X => B) x).comp (Algebra.adjoin B (Set.range (Pi.ringHom E.e))).val.toRingHom

theorem val_pre (x : X) (a : W) : val E x (E.pre a) = E.e x a := rfl
theorem val_const (x : X) (b : B) : val E x (algebraMap B E.Pre b) = b := rfl
theorem val_ext {f g : E.Pre} (h : ∀ x, val E x f = val E x g) : f = g := Subtype.ext (funext h)

theorem gen_mem {s : ℝ} {b : B} (h : ‖b‖ ≤ s) (a : W) : b • E.pre a ∈ L E s := AddSubgroup.subset_closure ⟨b, a, h, rfl⟩

theorem L_mono {s t : ℝ} (h : s ≤ t) : L E s ≤ L E t :=
  AddSubgroup.closure_mono fun _ ⟨b, a, hb, e⟩ => ⟨b, a, hb.trans h, e⟩

theorem const_mem (b : B) : algebraMap B E.Pre b ∈ L E ‖b‖ := by
  have := gen_mem E (le_refl ‖b‖) 1
  rwa [map_one, ← Algebra.algebraMap_eq_smul_one] at this

theorem pre_mem (a : W) : E.pre a ∈ L E ‖(1 : B)‖ := by
  have := gen_mem E (le_refl ‖(1 : B)‖) a
  rwa [one_smul] at this

theorem mul_mem {s t : ℝ} {f g : E.Pre} (hf : f ∈ L E s) (hg : g ∈ L E t) : f * g ∈ L E (s * t) := by
  induction hf using AddSubgroup.closure_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx
  | mem x hx =>
    obtain ⟨b, a, hb, rfl⟩ := hx
    induction hg using AddSubgroup.closure_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | neg x _ hx => rw [mul_neg]; exact neg_mem hx
    | mem y hy =>
      obtain ⟨b', a', hb', rfl⟩ := hy
      rw [smul_mul_smul_comm, ← map_mul]
      exact gen_mem E ((norm_mul_le _ _).trans
        (mul_le_mul hb hb' (norm_nonneg _) ((norm_nonneg _).trans hb))) _

theorem induction {p : E.Pre → Prop} (pre : ∀ a, p (E.pre a)) (const : ∀ b, p (algebraMap B E.Pre b))
    (add : ∀ f g, p f → p g → p (f + g)) (mul : ∀ f g, p f → p g → p (f * g)) (f : E.Pre) : p f := by
  obtain ⟨f, hf⟩ := f
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact pre a
  | algebraMap b => exact const b
  | add x y _ _ hx hy => exact add _ _ hx hy
  | mul x y _ _ hx hy => exact mul _ _ hx hy

theorem exists_mem (f : E.Pre) : ∃ s, 0 ≤ s ∧ f ∈ L E s := by
  refine induction E (p := fun f => ∃ s, 0 ≤ s ∧ f ∈ L E s) (fun a => ⟨_, norm_nonneg _, pre_mem E a⟩)
    (fun b => ⟨_, norm_nonneg _, const_mem E b⟩) ?_ ?_ f
  · rintro f g ⟨s, hs, hf⟩ ⟨t, _, hg⟩
    exact ⟨max s t, le_max_of_le_left hs, add_mem (L_mono E (le_max_left _ _) hf) (L_mono E (le_max_right _ _) hg)⟩
  · rintro f g ⟨s, hs, hf⟩ ⟨t, ht, hg⟩
    exact ⟨s * t, mul_nonneg hs ht, mul_mem E hf hg⟩

theorem N_le {s : ℝ} {f : E.Pre} (hs : 0 ≤ s) (hf : f ∈ L E s) : N E f ≤ s :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hs, hf⟩

theorem le_N {c : ℝ} {f : E.Pre} (h : ∀ s, 0 ≤ s → f ∈ L E s → c ≤ s) : c ≤ N E f :=
  le_csInf (exists_mem E f) fun s hs => h s hs.1 hs.2

theorem N_nonneg (f : E.Pre) : 0 ≤ N E f := le_N E fun _ h _ => h

theorem mem_of_lt {s : ℝ} {f : E.Pre} (h : N E f < s) : f ∈ L E s := by
  obtain ⟨t, ht, lt⟩ := exists_lt_of_csInf_lt (exists_mem E f) h
  exact L_mono E lt.le ht.2

theorem N_zero : N E 0 = 0 := le_antisymm (N_le E le_rfl (zero_mem _)) (N_nonneg E _)

theorem N_add (f g : E.Pre) : N E (f + g) ≤ max (N E f) (N E g) :=
  le_of_forall_gt_imp_ge_of_dense fun _ h =>
    N_le E ((N_nonneg E f).trans (max_lt_iff.1 h).1.le)
      (add_mem (mem_of_lt E (max_lt_iff.1 h).1) (mem_of_lt E (max_lt_iff.1 h).2))

theorem N_neg (f : E.Pre) : N E (-f) = N E f := by simp only [N, neg_mem_iff]

theorem N_mul (f g : E.Pre) : N E (f * g) ≤ N E f * N E g := by
  have c : Continuous fun ε : ℝ => (N E f + ε) * (N E g + ε) := by fun_prop
  have t := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at t
  refine ge_of_tendsto t (eventually_nhdsWithin_of_forall fun ε (h : 0 < ε) => ?_)
  exact N_le E (mul_nonneg (add_nonneg (N_nonneg E f) h.le) (add_nonneg (N_nonneg E g) h.le))
    (mul_mem E (mem_of_lt E (lt_add_of_pos_right _ h)) (mem_of_lt E (lt_add_of_pos_right _ h)))

theorem N_const_mul {β : B} {r : ℝ} (hr : 0 ≤ r) (h : ∀ b, ‖β * b‖ ≤ r * ‖b‖) (f : E.Pre) :
    N E (algebraMap B E.Pre β * f) ≤ r * N E f := by
  have key : ∀ {s : ℝ} {f : E.Pre}, f ∈ L E s → algebraMap B E.Pre β * f ∈ L E (r * s) := by
    intro s f hf
    induction hf using AddSubgroup.closure_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | neg x _ hx => rw [mul_neg]; exact neg_mem hx
    | mem y hy =>
      obtain ⟨b, a, hb, rfl⟩ := hy
      rw [← Algebra.smul_def, smul_smul]
      exact gen_mem E ((h b).trans (mul_le_mul_of_nonneg_left hb hr)) _
  have c : Continuous fun ε : ℝ => r * (N E f + ε) := by fun_prop
  have t := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at t
  refine ge_of_tendsto t (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => ?_)
  exact N_le E (mul_nonneg hr (add_nonneg (N_nonneg E f) e.le)) (key (mem_of_lt E (lt_add_of_pos_right _ e)))

theorem val_le [IsUltrametricDist B] (x : X) (f : E.Pre) : ‖val E x f‖ ≤ N E f := by
  refine le_N E fun s hs hf => ?_
  induction hf using AddSubgroup.closure_induction with
  | zero => rwa [map_zero, norm_zero]
  | add f g _ _ hf hg => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hf hg)
  | neg f _ hf => rwa [map_neg, norm_neg]
  | mem f hf =>
    obtain ⟨b, a, hb, rfl⟩ := hf
    rw [Algebra.smul_def, map_mul, val_const, val_pre]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (E.le x a)).trans hb)

theorem exists_sum {s : ℝ} {f : E.Pre} (hf : f ∈ L E s) : ∃ (n : ℕ) (b : Fin n → B) (a : Fin n → W),
    (∀ i, ‖b i‖ ≤ s) ∧ f = ∑ i, b i • E.pre (a i) := by
  induction hf using AddSubgroup.closure_induction with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨n, b, a, hb, rfl⟩ := hf
    obtain ⟨n', b', a', hb', rfl⟩ := hg
    refine ⟨n + n', Fin.append b b', Fin.append a a', fun i => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact hb i
      · rw [Fin.append_right]; exact hb' i
    · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  | neg f _ hf =>
    obtain ⟨n, b, a, hb, rfl⟩ := hf
    exact ⟨n, fun i => -b i, a, fun i => by rw [norm_neg]; exact hb i, by simp only [neg_smul, Finset.sum_neg_distrib]⟩
  | mem f hf =>
    obtain ⟨b, a, hb, rfl⟩ := hf
    exact ⟨1, fun _ => b, fun _ => a, fun _ => hb, by rw [Fin.sum_univ_one]⟩

theorem exists_map {B' : Type} [NormedCommRing B'] (E' : Evaluation B' W X)
    (φ : B →+* B') (le : ∀ b, ‖φ b‖ ≤ ‖b‖) (ψ : W →+* W) (h : ∀ x', ∃ x, ∀ a, E'.e x' (ψ a) = φ (E.e x a)) :
    ∃ F : E.Pre →+* E'.Pre, (∀ m, N E' (F m) ≤ N E m) ∧ (∀ b, F (algebraMap B _ b) = algebraMap B' _ (φ b)) ∧
      ∀ a, F (E.pre a) = E'.pre (ψ a) := by
  choose c hc using h
  have ex : ∀ f : E.Pre, ∃ g : E'.Pre, ∀ x', val E' x' g = φ (val E (c x') f) := by
    refine induction E (fun a => ⟨E'.pre (ψ a), fun x' => hc x' a⟩)
      (fun b => ⟨algebraMap B' _ (φ b), fun _ => rfl⟩) ?_ ?_
    · rintro f g ⟨f', hf⟩ ⟨g', hg⟩
      exact ⟨f' + g', fun x' => by simp only [map_add, hf, hg]⟩
    · rintro f g ⟨f', hf⟩ ⟨g', hg⟩
      exact ⟨f' * g', fun x' => by simp only [map_mul, hf, hg]⟩
  choose G hG using ex
  let F : E.Pre →+* E'.Pre :=
    { toFun := G
      map_one' := val_ext E' fun x => by simp only [hG, map_one]
      map_zero' := val_ext E' fun x => by simp only [hG, map_zero]
      map_mul' := fun f g => val_ext E' fun x => by simp only [hG, map_mul]
      map_add' := fun f g => val_ext E' fun x => by simp only [hG, map_add] }
  have h1 : ∀ b, F (algebraMap B _ b) = algebraMap B' _ (φ b) := fun b => val_ext E' fun x => hG _ x
  have h2 : ∀ a, F (E.pre a) = E'.pre (ψ a) := fun a => val_ext E' fun x => (hG _ x).trans (hc x a).symm
  refine ⟨F, fun m => le_N E fun s hs hm => N_le E' hs ?_, h1, h2⟩
  induction hm using AddSubgroup.closure_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | neg f _ hf => rw [map_neg]; exact neg_mem hf
  | mem f hf =>
    obtain ⟨b, a, hb, rfl⟩ := hf
    rw [Algebra.smul_def, map_mul, h1, h2, ← Algebra.smul_def]
    exact gen_mem E' ((le b).trans hb) _

end
end Fn

def seminorm : RingSeminorm E.Pre where
  toFun f := sInf {s | 0 ≤ s ∧ f ∈ AddSubgroup.closure {g | ∃ (b : B) (w : W), ‖b‖ ≤ s ∧ g = b • E.pre w}}
  map_zero' := Fn.N_zero E
  add_le' f g := (Fn.N_add E f g).trans (max_le_add_of_nonneg (Fn.N_nonneg E f) (Fn.N_nonneg E g))
  neg' := Fn.N_neg E
  mul_le' := Fn.N_mul E
instance : SeminormedCommRing E.Pre := { E.seminorm.toSeminormedRing with mul_comm := mul_comm }

def Lam : Type := Completion E.Pre
instance : NormedCommRing E.Lam := inferInstanceAs (NormedCommRing (Completion E.Pre))
instance : CompleteSpace E.Lam := inferInstanceAs (CompleteSpace (Completion E.Pre))

namespace Fn
section
omit [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B]

def toLam : E.Pre →+* E.Lam := Completion.coeRingHom (α := E.Pre)

theorem norm_eq (f : E.Pre) : ‖f‖ = N E f := rfl
theorem norm_toLam (f : E.Pre) : ‖toLam E f‖ = N E f := Completion.norm_coe f
theorem dense : DenseRange (toLam E) := Completion.denseRange_coe (α := E.Pre)

theorem N_const [IsUltrametricDist B] (b : B) : N E (algebraMap B E.Pre b) = ‖b‖ :=
  le_antisymm (N_le E (norm_nonneg _) (const_mem E b)) (E.nonempty.elim fun x => val_le E x (algebraMap B E.Pre b))

theorem norm_const_mul {β : B} {r : ℝ} (hr : 0 ≤ r) (h : ∀ b, ‖β * b‖ ≤ r * ‖b‖) (m : E.Lam) :
    ‖toLam E (algebraMap B E.Pre β) * m‖ ≤ r * ‖m‖ :=
  (dense E).induction_on (p := fun m => ‖toLam E (algebraMap B E.Pre β) * m‖ ≤ r * ‖m‖) m
    (isClosed_le (by fun_prop) (by fun_prop)) fun f => by
      rw [← map_mul, norm_toLam, norm_toLam]; exact N_const_mul E hr h f

theorem exists_extension {T : Type} [NormedCommRing T] [CompleteSpace T] (f : E.Pre →+* T) (le : ∀ m, ‖f m‖ ≤ N E m) :
    ∃ F : E.Lam →+* T, (∀ m, ‖F m‖ ≤ ‖m‖) ∧ ∀ m, F (toLam E m) = f m := by
  have c : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun m => by rw [one_mul]; exact le m
  obtain ⟨F, cF, hF⟩ : ∃ F : E.Lam →+* T, Continuous F ∧ ∀ m, F (toLam E m) = f m :=
    ⟨Completion.extensionHom f c, Completion.continuous_extension (f := f), Completion.extensionHom_coe f c⟩
  refine ⟨F, fun m => ?_, hF⟩
  refine (dense E).induction_on (p := fun m => ‖F m‖ ≤ ‖m‖) m (isClosed_le cF.norm continuous_norm) fun m => ?_
  rw [hF, norm_toLam]; exact le m

end
end Fn

instance : NormOneClass E.Lam :=
  ⟨by rw [← map_one (Fn.toLam E), Fn.norm_toLam, ← map_one (algebraMap B E.Pre), Fn.N_const, norm_one]⟩
instance : IsUltrametricDist E.Lam :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
    (Fn.dense E).induction_on₂ (p := fun x y => ‖x + y‖ ≤ max ‖x‖ ‖y‖) (isClosed_le (by fun_prop) (by fun_prop))
      (fun f g => by rw [← map_add, Fn.norm_toLam, Fn.norm_toLam, Fn.norm_toLam]; exact Fn.N_add E f g) x y
instance : Algebra B E.Lam := ((Completion.coeRingHom (α := E.Pre)).comp (algebraMap B E.Pre)).toAlgebra
def w : W →+* E.Lam := (Completion.coeRingHom (α := E.Pre)).comp E.pre

theorem norm_w (a : W) : ‖E.w a‖ ≤ 1 :=
  (Fn.norm_toLam E (E.pre a)).trans_le ((Fn.N_le E (norm_nonneg _) (Fn.pre_mem E a)).trans_eq norm_one)
theorem norm_const (b : B) : ‖algebraMap B E.Lam b‖ = ‖b‖ := (Fn.norm_toLam E _).trans (Fn.N_const E b)
instance {k : Type} [NormedField k] [NormedAlgebra k B] : NormedAlgebra k E.Lam :=
  { ((algebraMap B E.Lam).comp (algebraMap k B)).toAlgebra with
    norm_smul_le := fun c m => Fn.norm_const_mul E (β := algebraMap k B c) (norm_nonneg c)
      (fun b => by rw [← Algebra.smul_def]; exact norm_smul_le c b) m }
instance {k : Type} [NormedField k] [NormedAlgebra k B] : IsScalarTower k B E.Lam := .of_algebraMap_eq fun _ => rfl
theorem w_eq_const {a : W} {b : B} (h : ∀ x, E.e x a = b) : E.w a = algebraMap B E.Lam b :=
  congrArg (Fn.toLam E) (Fn.val_ext E (f := E.pre a) (g := algebraMap B E.Pre b) h)
theorem exists_near (m : E.Lam) {s η : ℝ} (lt : ‖m‖ < s) (pos : 0 < η) : ∃ (n : ℕ) (b : Fin n → B) (a : Fin n → W),
    (∀ i, ‖b i‖ ≤ s) ∧ ‖m - ∑ i, b i • E.w (a i)‖ ≤ η := by
  obtain ⟨f, hf⟩ := (Fn.dense E).exists_dist_lt m (lt_min pos (sub_pos.2 lt))
  rw [dist_eq_norm, lt_min_iff] at hf
  have h : Fn.N E f < s := by
    have := norm_sub_norm_le (Fn.toLam E f) m
    rw [norm_sub_rev, Fn.norm_toLam] at this
    linarith [hf.2]
  obtain ⟨n, b, a, hb, rfl⟩ := Fn.exists_sum E (Fn.mem_of_lt E h)
  refine ⟨n, b, a, hb, le_of_eq_of_le ?_ hf.1.le⟩
  simp only [map_sum, Algebra.smul_def, map_mul]
  rfl
theorem ext {T : Type} [NormedCommRing T] {F F' : E.Lam →+* T} (hF : Continuous F) (hF' : Continuous F')
    (const : ∀ b, F (algebraMap B _ b) = F' (algebraMap B _ b)) (h : ∀ a, F (E.w a) = F' (E.w a)) (m : E.Lam) : F m = F' m := by
  refine (Fn.dense E).induction_on (p := fun m => F m = F' m) m (isClosed_eq hF hF') ?_
  refine Fn.induction E h const (fun f g hf hg => ?_) (fun f g hf hg => ?_)
  · simp only [map_add, hf, hg]
  · simp only [map_mul, hf, hg]
theorem exists_ev (x : X) : ∃ v : E.Lam →ₐ[B] B, (∀ m, ‖v m‖ ≤ ‖m‖) ∧ ∀ a, v (E.w a) = E.e x a := by
  obtain ⟨F, le, hF⟩ := Fn.exists_extension E (Fn.val E x) (Fn.val_le E x)
  exact ⟨{ F with commutes' := fun b => hF (algebraMap B E.Pre b) }, le, fun a => hF (E.pre a)⟩
def ev (x : X) : E.Lam →ₐ[B] B := (E.exists_ev x).choose
theorem norm_ev (x : X) (m : E.Lam) : ‖E.ev x m‖ ≤ ‖m‖ := (E.exists_ev x).choose_spec.1 m
theorem ev_w (x : X) (a : W) : E.ev x (E.w a) = E.e x a := (E.exists_ev x).choose_spec.2 a

theorem exists_map {B' : Type} [NormedCommRing B'] [NormOneClass B'] [IsUltrametricDist B'] [CompleteSpace B'] (E' : Evaluation B' W X)
    (φ : B →+* B') (le : ∀ b, ‖φ b‖ ≤ ‖b‖) (ψ : W →+* W) (h : ∀ x', ∃ x, ∀ a, E'.e x' (ψ a) = φ (E.e x a)) :
    ∃ F : E.Lam →+* E'.Lam, (∀ m, ‖F m‖ ≤ ‖m‖) ∧ (∀ b, F (algebraMap B _ b) = algebraMap B' _ (φ b)) ∧ ∀ a, F (E.w a) = E'.w (ψ a) := by
  obtain ⟨G, hG, h1, h2⟩ := Fn.exists_map E E' φ le ψ h
  obtain ⟨F, hle, hF⟩ := Fn.exists_extension E ((Fn.toLam E').comp G) fun m => (Fn.norm_toLam E' _).trans_le (hG m)
  exact ⟨F, hle, fun b => (hF (algebraMap B E.Pre b)).trans (congrArg (Fn.toLam E') (h1 b)),
    fun a => (hF (E.pre a)).trans (congrArg (Fn.toLam E') (h2 a))⟩

end Evaluation

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
