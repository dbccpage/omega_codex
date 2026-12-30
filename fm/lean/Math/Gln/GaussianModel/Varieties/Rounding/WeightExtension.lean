import Gln.GaussianModel.Varieties.Rounding.NearlyAdditiveWeight
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.SelfGluing

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound FormsAsCovers.Hall ZeroObject
open scoped Freyd

section
variable {P : Type} [SmallCategory P] {C : Type*} [Category C] [Abelian C] [SemiLength C]

@[simp] theorem ranks_biprod (M N : P ⥤ C) : ranks (M ⊞ N) = ranks M + ranks N := funext fun m => by
  let F {ι : Type} [Fintype ι] (x : ι → P) : (P ⥤ C) ⥤ C := { obj M := ⨁ fun i => M.obj (x i), map f := biproduct.map fun i => f.app (x i) }
  have {ι : Type} [Fintype ι] (x : ι → P) : (F x).Additive := {}
  have {ι : Type} [Fintype ι] (x : ι → P) := preservesBinaryBiproducts_of_preservesBiproducts (F x)
  exact (rank_congr ((F m.src).mapBiprod M N) ((F m.tgt).mapBiprod M N) (by apply biprod.hom_ext <;> simp [Functor.mapBiprod_hom, F, m.comm (biprod.fst : M ⊞ N ⟶ _), m.comm (biprod.snd : M ⊞ N ⟶ _)])).trans (rank_biprod_map (m.map M).hom (m.map N).hom)

variable [Preadditive P]

scoped instance instAdditiveBiprodFunctor (M N : P ⥤ C) [M.Additive] [N.Additive] : (M ⊞ N).Additive := ⟨fun {X Y f g} => by
  have e (f : X ⟶ Y) := ((M ⊞ N).map f ≫= NatTrans.congr_app (biprod.total (X := M) (Y := N)) Y).trans (Category.comp_id _)
  rw [← e f, ← e g, ← e (f + g)]
  simp only [NatTrans.app_add, NatTrans.comp_app, Preadditive.comp_add, NatTrans.naturality_assoc, M.map_add, N.map_add, Preadditive.add_comp]; abel⟩

theorem exists_glued [Linear ℚ P] {D : LenCat ℚ} (M N : P ⥤ D) [M.Additive] [N.Additive] (e : ranks M = ranks N) :
    ∃ (E : LenCat ℚ) (J : LenFunctor ℚ D E 1), Nonempty (M ⋙ J.toFunctor ≅ N ⋙ J.toFunctor) := by
  have := Freyd.essentiallySmall_mat (P := P)
  have : (Freyd.matLift M).Additive := {}
  have : (Freyd.matLift N).Additive := {}
  let I := inducedFunctor (equivSmallModel.{0} (Mat_ P)).inverse.obj
  have : I.IsEquivalence := { essSurj := ⟨fun X => ⟨_, ⟨((equivSmallModel.{0} (Mat_ P)).unitIso.app X).symm⟩⟩⟩ }
  have : HasFiniteProducts (InducedCategory _ (equivSmallModel.{0} (Mat_ P)).inverse.obj) := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence I⟩
  have := @HasFiniteBiproducts.of_hasFiniteProducts _ _ _ this
  obtain ⟨g, gen⟩ := exists_generic ℚ (I ⋙ Freyd.matLift M) (I ⋙ Freyd.matLift N)
  have := hasBinaryBiproducts_of_finite_biproducts (InducedCategory _ (equivSmallModel.{0} (Mat_ P)).inverse.obj)
  have := gen.isIso fun f => congrFun e ⟨_, _, I.map f⟩
  obtain ⟨E, ⟨k⟩⟩ := exists_extension_iso g.J' g.J
  have i : Freyd.matLift M ⋙ g.J.toFunctor ≅ Freyd.matLift N ⋙ g.J'.toFunctor :=
    ((Functor.whiskeringLeft _ _ _).obj I).preimageIso (NatIso.ofComponents (fun V => asIso (g.app V)) g.naturality)
  exact ⟨.of E.D, g.J.trans E.J, ⟨Functor.isoWhiskerRight (Functor.isoWhiskerRight (embeddingIso M).symm g.J.toFunctor ≪≫ (Mat_.embedding P).isoWhiskerLeft i ≪≫
    Functor.isoWhiskerRight (embeddingIso N) g.J'.toFunctor) E.J.toFunctor ≪≫ N.isoWhiskerLeft k⟩⟩

end

theorem exists_common (C C' : LenCat ℚ) : ∃ D : LenCat ℚ, Nonempty (LenFunctor ℚ C D 1 × LenFunctor ℚ C' D 1) :=
  let ⟨g, _⟩ := exists_generic ℚ (𝟭 C) (0 : C ⥤ C'); ⟨.of g.D, ⟨g.J, g.J'⟩⟩

namespace Graded
variable {r w : ℕ} {B : Graded r} {C D : Type*} [Category C] [Abelian C] [SemiLength C] [Category D] [Abelian D] [SemiLength D] {X Y Z : B.Window w ⥤ C}
  {π : CatCenter B.Space} {K : ℝ} {ψ : Weight (B.Window w)} {μ : (B.Window w ⥤ C) → ℝ}

variable (π K ψ μ) in
structure Rounds : Prop where
  bound (M : B.Window w ⥤ C) [M.Additive] : Kills π (ranks M) → |μ M| ≤ K * len M
  add {S : ShortComplex (B.Window w ⥤ C)} : S.ShortExact → Short π S.f S.g → |μ S.X₂ - μ S.X₁ - μ S.X₃| ≤ K * (B.defect w (ranks S.X₁) + B.defect w (ranks S.X₃))
  regular (M : B.Window w ⥤ C) [M.Additive] : Kills π (ranks M) → B.defect w (ranks M) = 0 → μ M = ψ (ranks M)

variable (π K ψ μ) in
structure Nearly : Prop where
  add {X Y Z : B.Window w ⥤ C} {f : X ⟶ Y} {g : Y ⟶ Z} : Short π f g → |μ Y - μ X - μ Z| ≤ K * cost f g
  regular (M : B.Window w ⥤ C) [M.Additive] : Kills π (ranks M) → B.defect w (ranks M) = 0 → μ M = ψ (ranks M)

theorem Short.of_exact {S : ShortComplex (B.Window w ⥤ C)} (h : S.ShortExact) [S.X₂.Additive] (k : Kills π (ranks S.X₂)) : Short π S.f S.g :=
  have := h.mono_f; have := h.epi_g; have := additive_of_mono S.f; have := additive_of_epi S.g
  ⟨k.of_le (ranks_le_of_mono S.f), k, k.of_le (ranks_le_of_epi S.g), S.zero⟩

theorem Short.map {f : X ⟶ Y} {g : Y ⟶ Z} (h : Short π f g) {F : C ⥤ D} [F.Additive] (e : ∀ {X Y} (f : X ⟶ Y), rank (F.map f) = rank f) :
    Short π (Functor.whiskerRight f F) (Functor.whiskerRight g F) ∧ cost (Functor.whiskerRight f F) (Functor.whiskerRight g F) = cost f g := by
  obtain ⟨a, b, c, z⟩ := h
  exact ⟨⟨ranks_comp e X ▸ a, ranks_comp e Y ▸ b, ranks_comp e Z ▸ c, by rw [← Functor.whiskerRight_comp, z]; ext; simp⟩,
    by simp only [cost, gap, ← size_ranks, ranks_comp e, rank_def, Functor.whiskerRight_app, e]⟩

theorem Rounds.cokernel (h : Rounds π K ψ μ) (K0 : 0 ≤ K) (f : X ⟶ Y) [X.Additive] [Y.Additive] (a : Kills π (ranks X)) (b : Kills π (ranks Y)) :
    ∃ (Q : _) (q : Y ⟶ Q), Q.Additive ∧ Kills π (ranks Q) ∧ Epi q ∧ (∀ {Z} (g : Y ⟶ Z), f ≫ g = 0 → ∃ u, q ≫ u = g) ∧ len Q = len Y - rank f ∧
      B.defect w (ranks Q) ≤ B.defect w (ranks Y) + B.defect w (ranks X) + terms r w * (len X - rank f) ∧
      |μ Y - μ X - μ Q| ≤ K * ((1 + terms r w) * (len X - rank f) + 2 * B.defect w (ranks Y) + 3 * B.defect w (ranks Q)) := by
  obtain ⟨I, p, i, _, _, rfl⟩ : ∃ (I : _) (p : X ⟶ I) (i : _), Epi p ∧ Mono i ∧ p ≫ i = f := ⟨_, _, _, inferInstance, inferInstance, image.fac f⟩
  obtain ⟨N, k, z, s⟩ : ∃ (N : _) (k : N ⟶ X) (z : _), (ShortComplex.mk k p z).ShortExact := ⟨_, _, _, shortExact_kernel p⟩
  obtain ⟨Q, q, z', t⟩ : ∃ (Q : _) (q : Y ⟶ Q) (z : _), (ShortComplex.mk i q z).ShortExact := ⟨_, _, _, shortExact_cokernel i⟩
  have a₁ := h.add s (.of_exact s a); have a₂ := h.add t (.of_exact t b)
  obtain ⟨⟨k₁, -, -, -⟩, -, -, k₂, -⟩ := And.intro (Short.of_exact s a) (Short.of_exact t b)
  have d₁ := (defect_three z).1; have d₂ := (defect_three z').1; have l := h.bound N k₁; have := s.epi_g; have := t.epi_g
  have e := len_add _ s; have e' := len_add _ t
  rw [gap_eq_zero s] at d₁; rw [gap_eq_zero t] at d₂
  dsimp only at a₁ a₂ e e'
  rw [rank_eq_len p i rfl, e, e', add_sub_cancel_right, add_sub_cancel_left]
  simp only [abs_le] at *
  refine ⟨Q, q, ‹_›, k₂, ‹_›, fun g z => t.exact.desc' g (zero_of_epi_comp p (by simpa using z)), rfl, by linarith [defect_le N], ?_⟩
  constructor <;> linarith [mul_le_mul_of_nonneg_left d₂.2 K0, mul_le_mul_of_nonneg_left (defect_le N) K0]

theorem Rounds.nearly (h : Rounds π K ψ μ) (K0 : 0 ≤ K) : Nearly π (K * (5 + 4 * terms r w)) ψ μ := by
  refine ⟨fun {X Y Z f g} s => ?_, h.regular⟩
  obtain ⟨n₁, n₂, n₃, n₄⟩ := s.nonneg
  obtain ⟨a, b, c, z⟩ := s
  obtain ⟨Q, q, _, k, _, desc, e, d, l⟩ := h.cokernel K0 f a b
  obtain ⟨u, rfl⟩ := desc g z
  obtain ⟨R, -, _, k', -, -, e', -, l'⟩ := h.cokernel K0 u k c
  have t := (terms_pos (r := r) (w := w)).le
  grw [show μ Y - μ X - μ Z = μ Y - μ X - μ Q - (μ Z - μ Q - μ R) - μ R by ring, abs_sub, abs_sub, l, l', h.bound R k', ← mul_add, ← mul_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ K0
  have p := mul_le_mul_of_nonneg_left (rank_le_src u) t; have p' := mul_nonneg t (len_nonneg R); have d' := defect_le R
  simp only [cost, gap, rank_epi_comp, e, e'] at p p' d' n₄ ⊢
  linarith [mul_nonneg t n₁, mul_nonneg t n₂, mul_nonneg t n₃]

namespace Nearly
variable (h : Nearly π K ψ μ)
include h

theorem comp {F : D ⥤ C} [F.Additive] (e : ∀ {X Y} (f : X ⟶ Y), rank (F.map f) = rank f) : Nearly π K ψ fun M => μ (M ⋙ F) :=
  ⟨fun s => (s.map e).2 ▸ h.add (s.map e).1, fun M _ => ranks_comp e M ▸ h.regular (M ⋙ F)⟩

theorem iso (e : X ≅ Y) [X.Additive] [Y.Additive] (k : Kills π (ranks X)) : |μ X - μ Y| ≤ K * (2 * B.defect w (ranks X)) := by
  have z : Kills π (ranks (0 : B.Window w ⥤ C)) := by simp [Kills]
  simpa [h.regular 0 z (by simp), cost, gap, rank_of_mono e.hom, ← len_congr e, ← ranks_congr e, two_mul] using h.add (f := 0) (g := e.hom) ⟨z, k, ranks_congr e ▸ k, zero_comp⟩

theorem biprod [X.Additive] [Y.Additive] (a : Kills π (ranks X)) (b : Kills π (ranks Y)) :
    Kills π (ranks (X ⊞ Y)) ∧ |μ (X ⊞ Y) - μ X - μ Y| ≤ K * (2 * B.defect w (ranks (X ⊞ Y))) := by
  have k : Kills π (ranks (X ⊞ Y)) := fun P f e => by rw [ranks_biprod, Pi.add_apply, a P f e, b P f e, add_zero]
  refine ⟨k, (h.add ⟨a, k, b, biprod.inl_snd⟩).trans ?_⟩
  rw [cost, gap_eq_zero (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact, ranks_biprod, map_add]; linarith

end Nearly

theorem consistent (K0 : 0 ≤ K) (h : ∀ v : Values, ∃ μ : (_ ⥤ v.C) → ℝ, Nearly π K ψ μ) {x y ρ σ} (mx : x ∈ shorts w π) (my : y ∈ shorts w π)
    (mρ : ρ ∈ regulars w π) (mσ : σ ∈ regulars w π) (e : x.2.2 + ρ = y.2.2 + σ) : ψ ρ - ψ σ ≤ 6 * K * x.2.1 + 6 * K * y.2.1 := by
  have one {C D : LenCat ℚ} (J : LenFunctor ℚ C D 1) {X Y : C} (f : X ⟶ Y) : rank (J.map f) = rank f := (rank_map J.toFunctor f).trans (one_mul _)
  obtain ⟨⟨C₁, X, Y, Z, f, g, s, rfl⟩, C₂, X', Y', Z', f', g', s', rfl⟩ := And.intro mx my
  obtain ⟨⟨⟨C₃, P, _, rfl⟩, k, z⟩, ⟨C₄, P', _, rfl⟩, k', z'⟩ := And.intro mρ mσ
  obtain ⟨D, ⟨J₁, J₂, J₃, J₄⟩⟩ : ∃ D : LenCat ℚ, Nonempty (LenFunctor ℚ C₁ D 1 × LenFunctor ℚ C₂ D 1 × LenFunctor ℚ C₃ D 1 × LenFunctor ℚ C₄ D 1) :=
    let ⟨A, ⟨a, b⟩⟩ := exists_common C₁ C₂; let ⟨A', ⟨c, d⟩⟩ := exists_common C₃ C₄; let ⟨D, ⟨i, j⟩⟩ := exists_common A A'
    ⟨D, ⟨a.trans i, b.trans i, c.trans j, d.trans j⟩⟩
  obtain ⟨⟨a, b, c, -⟩, a', b', c', -⟩ := And.intro s s'
  obtain ⟨E, J, ⟨i⟩⟩ := exists_glued (((Y ⋙ J₁.toFunctor) ⊞ (P ⋙ J₃.toFunctor)) ⊞ (X' ⋙ J₂.toFunctor) ⊞ (Z' ⋙ J₂.toFunctor))
    (((Y' ⋙ J₂.toFunctor) ⊞ (P' ⋙ J₄.toFunctor)) ⊞ (X ⋙ J₁.toFunctor) ⊞ (Z ⋙ J₁.toFunctor)) (by simp only [ranks_biprod, ranks_lenFunctor, data] at e ⊢; linear_combination e)
  obtain ⟨v, F, _, same⟩ := exists_values E
  obtain ⟨μ, h⟩ := h v
  have n := (h.comp same).comp (one J)
  have sum {C C' : LenCat ℚ} (J : LenFunctor ℚ C D 1) (J' : LenFunctor ℚ C' D 1) {M : B.Window w ⥤ C} {N : B.Window w ⥤ C'} [M.Additive] [N.Additive]
    (a : Kills π (ranks M)) (b : Kills π (ranks N)) := n.biprod (X := M ⋙ J.toFunctor) (Y := N ⋙ J'.toFunctor) (by simpa) (by simpa)
  obtain ⟨k₁, l₁⟩ := sum J₁ J₃ b k; obtain ⟨k₂, l₂⟩ := sum J₂ J₂ a' c'; obtain ⟨k₃, l₃⟩ := sum J₂ J₄ b' k'; obtain ⟨k₄, l₄⟩ := sum J₁ J₁ a c
  obtain ⟨k₅, l₅⟩ := n.biprod k₁ k₂; have l₆ := (n.biprod k₃ k₄).2
  have l₇ := (h.comp same).iso i (by rwa [ranks_lenFunctor])
  have l₈ := (n.comp (one J₁)).add s; have l₉ := (n.comp (one J₂)).add s'
  have p := (n.comp (one J₃)).regular P k z; have p' := (n.comp (one J₄)).regular P' k' z'
  have d := congr(K * B.defect w $e)
  have := mul_nonneg K0 s.nonneg.2.2.2; have := mul_nonneg K0 s'.nonneg.2.2.2
  simp only [ranks_biprod, ranks_lenFunctor, map_add, map_sub, data, cost, z, z', abs_le] at l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ d ⊢
  linarith

theorem exists_weight (K0 : 0 ≤ K) (h : ∀ v : Values, ∃ μ : (_ ⥤ v.C) → ℝ, Nearly π K ψ μ) {ε : ℝ} (pos : 0 < ε) :
    ∃ χ, Near π (6 * K) ε χ ∧ ∀ ρ ∈ regulars w π, |χ ρ - ψ ρ| ≤ ε * B.size w ρ := by
  have a := isCone_shorts w π; have b := isCone_regulars w π
  have z : (0 : Ranks (B.Window w)) ∈ realised _ := realised_iff.2 ⟨⟨0, by simp, by simp⟩, fun _ => rfl⟩
  have z₁ : 0 ∈ shorts w π ∩ {x | x.1 ≤ 1} := by
    obtain ⟨D, -⟩ := z
    have k : Kills π (ranks (0 : B.Window w ⥤ D)) := by simp [Kills]
    exact ⟨⟨D, 0, 0, 0, 0, 0, ⟨k, k, k, zero_comp⟩, by simp [data, cost, gap]⟩, zero_le_one (α := ℝ)⟩
  have z₂ : 0 ∈ regulars w π ∩ {x | B.size w x ≤ 1} := ⟨⟨z, fun _ _ _ => rfl, map_zero _⟩, by simp⟩
  obtain ⟨χ, l⟩ := exists_factor (a.compact.prod b.compact) (a.convex.prod b.convex) ⟨z₁, z₂⟩ (.coprod (.snd ℝ ℝ _ ∘L .snd ℝ ℝ _) (.id ..)) (ψ ∘L .snd ..)
    ((6 * K) • .fst ℝ ℝ _ ∘L .snd ℝ ℝ _ ∘L .fst ..) (fun u m v n => consistent K0 h m.1.1 n.1.1 m.2.1 n.2.1) pos
  exact ⟨χ, fun _ => a.abs_le (f := χ ∘L .snd ℝ ℝ _ ∘L .snd ℝ ℝ _) (c := (6 * K) • .fst ℝ ℝ _ ∘L .snd ℝ ℝ _) fun x m => by simpa using l (x, 0) ⟨m, z₂⟩,
    fun _ m => by simpa using b.abs_le (f := χ - ψ) (c := 0) (fun x m => by simpa using l (0, x) ⟨z₁, m⟩) m⟩

end Graded
end GaussianVarieties.Round
