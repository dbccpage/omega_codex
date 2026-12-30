import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Equations

noncomputable section
namespace FormsAsCovers.Blur.Different
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent 𝔸 Diagonal Submodule

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Square L n) {Ω : Type} {θ C C' δ δ' : ℝ} {D D' : ℝ × ℝ} {s : S.R} {ξ : S.Amb}
  {B B' : Set (Label n)} {U V W : Set Ω} {X Y : Submodule S.Λ S.Amb}

abbrev act (s : S.R) : S.Amb →ₗ[S.Λ] S.Amb := DistribSMul.toLinearMap S.Λ S.Amb s

theorem theta_mem (p : 0 ≤ δ) : S.theta (δ, δ) ∈ S.sec (δ, δ) := by simpa [Square.theta] using S.mul_mem (S.Θ_mem p).1 (S.Θ_mem p).2

theorem commute_Θ (φ : S.R₁ →ₒ S.R) (t s) : Commute (φ (S.Θ t)) s := (Apart.of_fixed fun g => by rw [← map_smul, S.Θ_scalar]).commute
theorem commute_theta (D s) : Commute (S.theta D) s := (commute_Θ ..).mul_left (commute_Θ ..)

theorem theta_add (D D') : S.theta (D + D') = S.theta D * S.theta D' := by
  simp only [Square.theta, Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul, map_mul]; exact (commute_Θ ..).mul_mul_mul_comm ..

theorem im_mul (s s' D) : S.im (s * s') D = (S.im s' D).map (act S s) := by ext; simp [Square.im, mul_smul]

theorem map_zero_of (s) (h : S.G X Y = 0) : S.G (X.map (act S s)) (Y.map (act S s)) = 0 := nonpos_iff_eq_zero.1 ((S.G.map_le ..).trans h.le)

theorem span_le {D₀} (h : ∀ f ∈ S.eqns B θ D₀, ∀ ξ ∈ S.Γ (D - D₀), f • ξ ∈ X) : S.span B θ D₀ D ≤ X := iSup₂_le fun f m => map_le_iff_le_comap.2 (h f m)

theorem mem_ideal {f} (h : f ∈ S.eqns B θ D) (m : ξ ∈ S.Γ D') : f • ξ ∈ S.ideal B θ (D + D') :=
  mem_iSup_of_mem D (mem_iSup_of_mem f (mem_iSup_of_mem h ⟨ξ, by simpa, rfl⟩))

theorem smul_mem_ideal (h : s ∈ S.sec D) (m : ξ ∈ S.ideal B θ D') : s • ξ ∈ S.ideal B θ (D + D') :=
  iSup_le (fun _ => span_le S (X := (S.ideal B θ (D + D')).comap (act S s)) fun f e η k => by
    simpa [mul_smul] using mem_ideal S ⟨S.mul_mem h e.1, e.2.mul_left (S.poly_mem h)⟩ k) m

variable (θ) (A : Ω → Set (Label n))

def vanishing (U : Set Ω) (D : ℝ × ℝ) : Submodule S.Λ S.Amb := S.Γ D ⊓ ⨅ ω ∈ U, S.ideal (A ω) θ D

def Coprime (C δ : ℝ) (U V : Set Ω) : Prop :=
  ∀ D ≥ (C, C), S.G (S.im (S.theta (δ, δ)) D) (vanishing S θ A U ((δ, δ) + D) ⊔ vanishing S θ A V ((δ, δ) + D)) = 0

variable {S θ A}

theorem mem_vanishing : ξ ∈ vanishing S θ A U D ↔ ξ ∈ S.Γ D ∧ ∀ ω ∈ U, ξ ∈ S.ideal (A ω) θ D := by simp [vanishing]
theorem vanishing_anti (h : U ⊆ V) : vanishing S θ A V D ≤ vanishing S θ A U D := inf_le_inf_left _ (biInf_mono h)

theorem smul_mem_vanishing (h : s ∈ S.sec D) (m : ξ ∈ vanishing S θ A U D') : s • ξ ∈ vanishing S θ A U (D + D') :=
  mem_vanishing.2 ((mem_vanishing.1 m).imp (S.smul_mem h) fun k ω u => smul_mem_ideal S h (k ω u))

theorem vanishing_union : vanishing S θ A (U ∪ V) D = vanishing S θ A U D ⊓ vanishing S θ A V D := by rw [vanishing, iInf_union, inf_inf_distrib_left]; rfl

theorem coprime_empty (p : 0 ≤ δ) : Coprime S θ A C δ U ∅ := fun _ _ =>
  S.G.eq_zero (map_le_iff_le_comap.2 fun _ m => mem_sup_right (mem_vanishing.2 ⟨S.smul_mem (theta_mem S p) m, by simp⟩))

namespace Coprime

theorem mono {U' V'} (h : Coprime S θ A C δ U V) (l : C ≤ C') (u : U' ⊆ U) (v : V' ⊆ V) : Coprime S θ A C' δ U' V' := fun D d =>
  S.G.zero_trans (h D (le_trans ⟨l, l⟩ d)) (S.G.eq_zero (sup_le_sup (vanishing_anti u) (vanishing_anti v)))

theorem trans (h : Coprime S θ A C δ (U ∪ V) W) (k : Coprime S θ A C δ' U V) (p : 0 ≤ δ) (p' : 0 ≤ δ') : Coprime S θ A C (δ + δ') U (V ∪ W) := fun D d => by
  rw [← Prod.mk_add_mk, theta_add, im_mul, add_assoc]
  refine S.G.zero_trans (map_zero_of S _ (k D d)) ?_
  replace h := h ((δ', δ') + D) (le_add_of_nonneg_of_le ⟨p', p'⟩ d)
  generalize (δ', δ') + D = D at h
  have le (U) : (vanishing S θ A U D).map (act S (S.theta (δ, δ))) ≤ vanishing S θ A U ((δ, δ) + D) := map_le_iff_le_comap.2 fun _ => smul_mem_vanishing (theta_mem S p)
  rw [← S.G.le_closure_iff, Submodule.map_sup, sup_le_iff, S.G.le_closure_iff, S.G.le_closure_iff]
  refine ⟨S.G.eq_zero (le_sup_of_le_left (le U)), S.G.zero_trans (S.G.inf_eq_zero.2 ⟨S.G.zero_trans (S.G.eq_zero (map_mono inf_le_left)) h, S.G.eq_zero (le V)⟩) (S.G.eq_zero ?_)⟩
  rw [sup_inf_assoc_of_le _ (vanishing_anti Set.subset_union_right), inf_comm, ← vanishing_union]
  exact sup_le_sup_right (vanishing_anti Set.subset_union_left) _

theorem weaken (h : Coprime S θ A C δ U V) (p : 0 ≤ δ) (l : δ ≤ δ') : Coprime S θ A C δ' U V := by
  simpa using (coprime_empty (sub_nonneg.2 l)).trans h (sub_nonneg.2 l) p

theorem union (h : Coprime S θ A C' δ U W) (k : S.Meets θ C δ' B B') (u : ∀ ω ∈ U, A ω ⊆ B) (v : ∀ ω ∈ V, A ω ⊆ B') (l : C ≤ C') (p : 0 ≤ δ) (p' : 0 ≤ δ') :
    Coprime S θ A (C' + C) (δ + δ') U (V ∪ W) := fun D d => by
  rw [← Prod.mk_add_mk, theta_add, im_mul, add_assoc]
  refine S.G.zero_trans (map_zero_of S _ (k D (le_trans (by simpa) d))) ?_
  replace h := h ((δ', δ') + D - (C, C)) (le_sub_iff_add_le.2 (le_add_of_nonneg_of_le ⟨p', p'⟩ d))
  generalize (δ', δ') + D = D at h
  have mem {U B f ξ D} (u : ∀ ω ∈ U, A ω ⊆ B) (e : f ∈ S.eqns B θ (C, C)) (m : ξ ∈ S.Γ D) : f • ξ ∈ vanishing S θ A U ((C, C) + D) :=
    mem_vanishing.2 ⟨S.smul_mem e.1 m, fun ω i => mem_ideal S ⟨e.1, e.2.subset (u ω i)⟩ m⟩
  rw [← S.G.le_closure_iff, Submodule.map_sup, sup_le_iff]
  constructor
  · exact map_le_iff_le_comap.2 (span_le S fun f e ξ m => S.G.le_closure _ (mem_sup_left (smul_mem_vanishing (theta_mem S p) (by simpa using mem u e m))))
  simp only [Square.span, Submodule.map_iSup, iSup_le_iff]
  intro f e
  rw [S.G.le_closure_iff, ← im_mul, (commute_theta ..).eq, im_mul, show (δ, δ) + D = (C, C) + ((δ, δ) + (D - (C, C))) by abel]
  refine S.G.zero_trans (map_zero_of S f h) (S.G.eq_zero ?_)
  rw [Submodule.map_sup, vanishing_union]
  exact sup_le_sup (map_le_iff_le_comap.2 fun _ => smul_mem_vanishing e.1) (map_le_iff_le_comap.2 fun _ m => ⟨mem v e m.1, smul_mem_vanishing e.1 m⟩)

theorem inter (h : Coprime S θ A C δ U Uᶜ) (k : Coprime S θ A C δ' V Vᶜ) (p : 0 ≤ δ) (p' : 0 ≤ δ') : Coprime S θ A C (δ + δ') (U ∩ V) (U ∩ V)ᶜ :=
  ((h.mono le_rfl (Set.inter_union_compl U V).le le_rfl).trans (k.mono le_rfl Set.inter_subset_right Set.inter_subset_right) p p').mono le_rfl le_rfl (by grind)

end Coprime

theorem coprime_shell {ι : Type} (t : Finset ι) {B' : ι → Set (Label n)} (h : ∀ i ∈ t, S.Meets θ C δ B (B' i)) (c : 0 ≤ C) (p : 0 ≤ δ) :
    Coprime S θ A ((t.card + 1) * C) (t.card * δ) {ω | A ω ⊆ B} {ω | ∃ i ∈ t, A ω ⊆ B' i} := by
  induction t using Finset.cons_induction with
  | empty => simpa using coprime_empty le_rfl
  | cons i t _ k =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.card_cons, Nat.cast_succ, add_one_mul _ δ, add_one_mul _ C]
    exact ((k h.2).union (V := {ω | A ω ⊆ B' i}) h.1 (fun _ => id) (fun _ => id) (le_mul_of_one_le_left c (by simp)) (by positivity) p).mono le_rfl le_rfl
      fun _ => by simp

theorem coprime_tower {U : ℕ → Set Ω} {δ : ℕ → ℝ} (p : ∀ j, 0 ≤ δ j) (anti : ∀ j, U (j + 1) ⊆ U j) (m : ℕ)
    (h : ∀ j < m, Coprime S θ A C (δ j) (U (j + 1)) (U j \ U (j + 1))) : Coprime S θ A C (∑ j ∈ .range m, δ j) (U m) (U 0 \ U m) := by
  induction m with
  | zero => simpa using coprime_empty le_rfl
  | succ m i =>
    rw [Finset.sum_range_succ]
    exact (((i fun j l => h j (by omega)).mono le_rfl (Set.union_subset (anti m) Set.sdiff_subset) le_rfl).trans (h m m.lt_succ_self)
      (Finset.sum_nonneg fun j _ => p j) (p m)).mono le_rfl le_rfl (by grind)

theorem glues [Finite Ω] (h : ∀ ω, Coprime S θ A C C {ω} {ω}ᶜ) : S.Glues θ C A := fun D d => by
  classical
  nth_rw 1 [← iSup_map_single]
  refine S.G.iSup_eq_zero.2 fun ω => S.G.zero_trans (nonpos_iff_eq_zero.1 ((S.G.map_le ..).trans (h ω D d).le)) (S.G.eq_zero (map_le_iff_le_comap.2 fun _ m => ?_))
  obtain ⟨a, x, b, y, rfl⟩ := mem_sup.1 m
  refine mem_sup.2 ⟨_, ⟨b, y.1, rfl⟩, fun i => if i = ω then a else -b, fun i _ => ?_, funext fun i => ?_⟩ <;> obtain rfl | e := eq_or_ne i ω
  · simpa using (mem_vanishing.1 x).2 i rfl
  · simpa [e] using (mem_vanishing.1 y).2 i e
  · simp [add_comm]
  · simp [e]

end FormsAsCovers.Blur.Different
