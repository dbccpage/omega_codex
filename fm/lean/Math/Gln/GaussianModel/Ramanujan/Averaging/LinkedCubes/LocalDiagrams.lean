import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.Defs
import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.MeanFunctors

noncomputable section
namespace RamanujanBound.Average.Link
open CategoryTheory Limits

structure Shape (Γ : Type) [One Γ] : Type 1 where
  V : Type
  X : Type
  [vertices : Finite V]
  [arrows : Finite X]
  src : X → V
  tgt : X → V
  Δ : Finset Γ
  one : 1 ∈ Δ
  c : ℝ

attribute [instance] Shape.vertices Shape.arrows

variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} {Γ : Type} [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ] {K : Type} [Field K]
  {C D : LenCat K} {A B : Type} [Fintype A] [Fintype B] {S : Shape Γ} {Δ Δ' : Finset Γ} {δ ε : ℝ}

theorem isLocal_of_coloured {U V : Coloured 𝒞 C} {f : U.obj ⟶ V.obj} (m : 1 ∈ Δ) (h : ∀ B, U.e B ≫ f = f ≫ V.e B) : IsLocal Δ U V f := by
  classical
  exact ⟨fun γ => if γ = 1 then f else 0, fun γ B => by by_cases e : γ = 1 <;> simp [e, h], by simp [m]⟩

theorem isLocal_mono {U V : Coloured 𝒞 C} {f : U.obj ⟶ V.obj} (l : Δ ⊆ Δ') : IsLocal Δ U V f → IsLocal Δ' U V f := by
  classical
  rintro ⟨g, h, rfl⟩
  exact ⟨fun γ => if γ ∈ Δ then g γ else 0, fun γ B => by by_cases e : γ ∈ Δ <;> simp [e, h γ B], by simp [Finset.inter_eq_right.2 l]⟩

variable (𝒞 S C) in
structure Diagram where
  E : S.V → Coloured 𝒞 C
  f (x) : (E (S.src x)).obj ⟶ (E (S.tgt x)).obj
  dense (v B) : rank ((E v).e B) ≤ S.c * 𝒞.mass B
  isLocal (x) : IsLocal S.Δ (E (S.src x)) (E (S.tgt x)) (f x)

abbrev Avg.diagram (M : Avg A C D) (Z : A → Diagram 𝒞 C S) : Diagram 𝒞 D S where
  E v := ⟨M.obj fun a => ((Z a).E v).obj, fun B => M.map fun a => ((Z a).E v).e B,
    ⟨by simp only [((Z _).E v).rules.top, M.map_id], fun _ _ => by simp only [((Z _).E v).rules.inf, M.map_comp],
      fun d => by simp only [((Z _).E v).rules.sup d, M.map_add]⟩, S.c, fun B => M.rank_le fun a => (Z a).dense v B⟩
  f x := M.map fun a => (Z a).f x
  dense v B := M.rank_le fun a => (Z a).dense v B
  isLocal x := by
    choose g h e using fun a => (Z a).isLocal x
    exact ⟨fun γ => M.map (g · γ), fun γ B => M.comm (h · γ B), by simp only [e, M.map_sum]⟩

structure Matches (Z Z' : Diagram 𝒞 C S) (φ : ∀ v, (Z.E v).obj ⟶ (Z'.E v).obj) (ε : ℝ) : Prop where
  iso (v) : isoError (φ v) ≤ ε
  arrow (x) : rank (Z.f x ≫ φ _ - φ _ ≫ Z'.f x) ≤ ε

theorem Avg.matches (M : Avg A C D) {Z Z' : A → Diagram 𝒞 C S} {φ : ∀ a v, ((Z a).E v).obj ⟶ ((Z' a).E v).obj}
    (h : ∀ a, Matches (Z a) (Z' a) (φ a) ε) : Matches (M.diagram Z) (M.diagram Z') (fun v => M.map (φ · v)) ε :=
  ⟨fun v => M.isoError_le fun a => (h a).iso v, fun x => M.comm_le fun a => (h a).arrow x⟩

structure Splits (U : Coloured 𝒞 C) (P : B → (U.obj ⟶ U.obj)) : Prop where
  sum : ∑ b, P b = 𝟙 _
  idem (b) : P b ≫ P b = P b
  orth (a b) : a ≠ b → P a ≫ P b = 0
  comm (b B) : U.e B ≫ P b = P b ≫ U.e B

theorem Splits.correct {U V : Coloured 𝒞 C} {P : B → _} {Q : B → _} (p : Splits U P) (q : Splits V Q) (f : U.obj ⟶ V.obj)
    (c : ∀ B, U.e B ≫ f = f ≫ V.e B) (h : ∀ b, rank (P b ≫ f - f ≫ Q b) ≤ δ) :
    ∃ g, rank (g - f) ≤ Fintype.card B * δ ∧ (∀ B, U.e B ≫ g = g ≫ V.e B) ∧ ∀ b, P b ≫ g = g ≫ Q b := by
  refine ⟨∑ b, P b ≫ f ≫ Q b, ?_, fun B => ?_, fun b => ?_⟩
  · have e : ∑ b, P b ≫ f ≫ Q b - f = ∑ b, (P b ≫ f - f ≫ Q b) ≫ Q b := by simp [q.idem, ← Preadditive.comp_sum, q.sum]
    rw [e]
    exact (rank_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => (rank_comp_le_left _ _).trans (h b)).trans (by simp))
  · simp [Preadditive.comp_sum, Preadditive.sum_comp, reassoc_of% p.comm, reassoc_of% c, q.comm]
  · rw [Preadditive.comp_sum, Preadditive.sum_comp, Fintype.sum_eq_single b fun a n => by simp [reassoc_of% p.orth b a n.symm],
      Fintype.sum_eq_single b fun a n => by simp [q.orth a b n]]
    simp [reassoc_of% p.idem, q.idem]

variable (𝒞 S B) in
theorem exists_matching {p : ℕ} (F : Fld p) [IsHard F.L] [𝒞.FiniteEntropy Γ] (pos : 0 < ε) : ∃ R : ℕ, ∀ {K : Type} [Field K] {C : LenCat K},
    C.Over F → ∀ {A : Type} [Fintype A], R ≤ Fintype.card A → ∀ (Z : A → Diagram 𝒞 C S) (P : ∀ a v, B → (((Z a).E v).obj ⟶ ((Z a).E v).obj)),
    (∀ a v, Splits _ (P a v)) → ∃ (D : LenCat K) (M : Bool → Avg A C D) (φ : _), D.Over F ∧ (∀ a, (M true).w a = 0 ∨ (M false).w a = 0) ∧
      Matches ((M true).diagram Z) ((M false).diagram Z) φ ε ∧
      (∀ v B, ((M true).map fun a => ((Z a).E v).e B) ≫ φ v = φ v ≫ (M false).map fun a => ((Z a).E v).e B) ∧
      ∀ v b, (M true).map (P · v b) ≫ φ v = φ v ≫ (M false).map (P · v b) := by
  have := Fintype.ofFinite S.V
  have := Fintype.ofFinite S.X
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt pos (1 + S.Δ.card + 2 * Fintype.card B)
  have nonneg : 0 ≤ S.Δ.card * δ := by positivity
  obtain ⟨R, h⟩ := pigeonhole F 𝒞 (Γ := Γ) (X := S.X × S.Δ ⊕ S.V × B) (Sum.elim (S.src ·.1) (·.1)) (Sum.elim (S.tgt ·.1) (·.1))
    (Sum.elim (·.2.1) fun _ => 1) S.c pos
  refine ⟨R, fun {K} _ C ov A _ big Z P split => ?_⟩
  choose g hg e using fun a => (Z a).isLocal
  obtain ⟨D, M, N, φ, ov, disj, err, col⟩ := h ov big (fun v a => (Z a).E v) (Sum.rec (fun x a => g a x.1 x.2) fun x a => P a x.1 x.2)
    (fun v a => (Z a).dense v) (Sum.rec (fun x a => hg a x.1 x.2) fun x a => Coloured.Hom.isMap ⟨_, (split a x.1).comm x.2⟩)
  have iso (v) : isoError (φ v) ≤ δ := le_trans (le_add_of_le_of_nonneg
    (Finset.single_le_sum (fun v _ => isoError_nonneg (φ v)) (Finset.mem_univ v)) (Finset.sum_nonneg fun _ _ => rank_nonneg _)) err
  have arrow := (le_add_of_nonneg_left (Finset.sum_nonneg fun v _ => isoError_nonneg (φ v))).trans err
  replace arrow (x) := ge_trans arrow (Finset.single_le_sum (fun _ _ => rank_nonneg _) (Finset.mem_univ x))
  have splits (M : Avg A C D) (v) : Splits ((M.diagram Z).E v) fun b => M.map (P · v b) :=
    ⟨by simp only [← M.map_sum, (split _ v).sum, M.map_id], fun b => by simp only [← M.map_comp, (split _ v).idem],
      fun a b n => by simp only [← M.map_comp, (split _ v).orth a b n, M.map_zero], fun b B => M.comm fun a => (split a v).comm b B⟩
  choose ψ near col' keep using fun v => (splits (.ofMean M) v).correct (splits (.ofMean N) v) (φ v) (col v) fun b => arrow (.inr (v, b))
  refine ⟨D, fun σ => cond σ (.ofMean M) (.ofMean N), ψ, ov, disj, ⟨fun v => ?_, fun x => ?_⟩, col', keep⟩
  · exact (isoError_le_add_rank (ψ v) (φ v)).trans (by linarith [iso v, near v])
  have key {U V U' V' : D} (f : U ⟶ V) (f' : U' ⟶ V') {a a' : U ⟶ U'} {b b' : V ⟶ V'} (ha : rank (a - a') ≤ Fintype.card B * δ)
      (hb : rank (b - b') ≤ Fintype.card B * δ) (h : rank (f ≫ b' - a' ≫ f') ≤ S.Δ.card * δ) : rank (f ≫ b - a ≫ f') ≤ ε := by
    rw [show f ≫ b - a ≫ f' = f ≫ b' - a' ≫ f' + (f ≫ (b - b') - (a - a') ≫ f') by simp; abel]
    grw [rank_add_le, h, rank_sub_le, rank_comp_le_right, rank_comp_le_left]
    linarith
  refine key ((Avg.ofMean M).map fun a => (Z a).f x) ((Avg.ofMean N).map fun a => (Z a).f x) (near _) (near _) ?_
  rw [funext (e · x), Avg.map_sum, Avg.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, ← Finset.sum_sub_distrib]
  exact (rank_sum_le _ _).trans ((Finset.sum_le_sum fun γ m => arrow (.inl (x, ⟨γ, m⟩))).trans (by simp))

end RamanujanBound.Average.Link
