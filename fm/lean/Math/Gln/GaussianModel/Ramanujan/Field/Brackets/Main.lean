import Gln.GaussianModel.Ramanujan.Field.Brackets.BracketsOfLattice
import Gln.GaussianModel.Ramanujan.Field.LengthCategories

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Filter
open GaussianFoundations.Laurent (OpField)

variable {p : ℕ} {F : Fld p} {Λ K : Type} [CommRing Λ] [Field K] [Algebra Λ K] {𝓛 : Type} [SmallCategory 𝓛] [Preadditive 𝓛] [Linear Λ 𝓛]
  [HasFiniteBiproducts 𝓛] {ν : 𝓛 → ℝ} {S : Set (ShortComplex 𝓛)}

namespace Brackets

local instance instHasBinaryBiproducts_gaussianModel_1 : HasBinaryBiproducts 𝓛 := hasBinaryBiproducts_of_finite_biproducts _

variable {R : Type} [OpField R] (h : F.Embeds R) [M : HasModel K ν S]
  (H : ∀ r, ∃ (D : LenCat K) (B : (Fin r → 𝓛) ⥤ D), IsBracket Λ K ν S B 1 ∧ Nonempty (R →+* End B))
include h H

open ZeroObject in
theorem exists_action (X : 𝓛) : ∃ (D : LenCat K) (Y : D) (φ : End X →+* End Y), D.Over F ∧ (∀ a : Λ, φ (a • 𝟙 X) = algebraMap Λ K a • 𝟙 Y) ∧
    ∀ (a b : X ⟶ X) w, Pair K ν S a b w → rank (φ a) = w := by
  have nonneg (X) : 0 ≤ ν X := let ⟨_, _, _, _, l⟩ := M.out; l X ▸ len_nonneg _
  have Z (r) (p : 0 < ν X ^ r) := (H r).elim fun _ ⟨_, b, ρ⟩ => nonempty_slots (Λ := Λ) (K := K) (S := S) (R := R) b ρ.some p
  obtain z | pos := (nonneg X).eq_or_lt
  · obtain ⟨Z⟩ := Z 0 (by simp)
    obtain ⟨R', _, _, ⟨j⟩⟩ := exists_scalars_of_commute _ _ Z.ρ_σ
    have e (x y : (0 : Space K R') ⟶ 0) : x = y := (isZero_zero _).eq_of_src ..
    refine ⟨Space K R', 0, ⟨⟨⟨0, e ..⟩, fun _ _ => e ..⟩, e .., fun _ _ => e ..⟩, (h.trans j).over, fun _ => e .., fun a b w ⟨_, _, ⟨U, _, u, _⟩, V, _, v, _⟩ => ?_⟩
    exact rank_zero.trans (by linarith [nonneg U, nonneg V])
  obtain ⟨R', _, _, j, m, -, s, n⟩ := Slots.exists_field (fun r => (Z r (by positivity)).some) ⟨𝟙 X, by simpa using (pair_id (K := K) (ν := ν) (S := S) X).symm⟩
    (fun x p ⟨y, t⟩ => ⟨y, ⟨x, one_sub_mul p _ ▸ t.symm⟩, t.right⟩) (Classical.arbitrary _)
  obtain ⟨T⟩ := Space.exists_scale (K := K) (R := R') pos.le
  refine ⟨_, T.obj (Space.W K R'), .comp (.mk' (T.mapEnd _) fun _ _ => T.toFunctor.map_add) ((Space.op K).toRingHom.comp m), (h.trans j).over,
    fun a => ?_, fun a b w t => (rank_map T.toFunctor (Space.op K (m a))).trans ?_⟩
  · exact (congrArg (T.map <| Space.op K ·) (s _ _ ⟨a, rfl, rfl⟩)).trans (by rw [AlgEquiv.commutes]; exact (T.toFunctor.map_smul (algebraMap Λ K a) (𝟙 _)).trans (by simp))
  rw [Space.rank_op, n a (w / ν X) ⟨b, by rwa [div_mul_cancel₀ _ pos.ne']⟩, mul_div_cancel₀ _ pos.ne']

theorem exists_stage (I : Finset 𝓛) : ∃ (D : LenCat K) (T : 𝓛 → D) (m : ∀ {X Y}, (X ⟶ Y) →+ (T X ⟶ T Y)), D.Over F ∧ (∀ X, m (𝟙 X) = 𝟙 _) ∧
    (∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), Y ∈ I → m (f ≫ g) = m f ≫ m g) ∧ (∀ (a : Λ) {X Y} (f : X ⟶ Y), m (a • f) = algebraMap Λ K a • m f) ∧
      ∀ X ∈ I, ∀ (a b : X ⟶ X) w, Pair K ν S a b w → rank (m a) = w := by
  obtain ⟨B, e⟩ : ∃ B : 𝓛, ∀ X ∈ I, ∃ X', Nonempty (B ≅ X ⊞ X') := by
    induction I using Finset.cons_induction with
    | empty => exact ⟨⨁ Fin.elim0, by simp⟩
    | cons X I _ k =>
      obtain ⟨B, k⟩ := k
      exact ⟨X ⊞ B, (Finset.forall_mem_cons ..).2 ⟨⟨B, ⟨.refl _⟩⟩, fun Y m =>
        let ⟨_, ⟨e⟩⟩ := k Y m; ⟨_, ⟨biprod.braiding .. ≪≫ biprod.mapIso e (.refl _) ≪≫ biprod.associator ..⟩⟩⟩⟩
  obtain ⟨D, Y, φ, o, s, r⟩ := exists_action h H B
  obtain ⟨ψ, mul, s, r⟩ : ∃ ψ : (B ⟶ B) →+ (Y ⟶ Y), (∀ x y, ψ x ≫ ψ y = ψ (x ≫ y)) ∧ (∀ a : Λ, ψ (a • 𝟙 B) = algebraMap Λ K a • 𝟙 Y) ∧
    ∀ a b w, Pair K ν S a b w → rank (ψ a) = w := ⟨φ.toAddMonoidHom, fun x y => (φ.map_mul y x).symm, s, r⟩
  replace s (a : Λ) (x) : ψ (a • x) = algebraMap Λ K a • ψ x := by simpa [s] using (mul (a • 𝟙 B) x).symm
  have part (X : 𝓛) : ∃ (i : X ⟶ B) (p : B ⟶ X), p ≫ i ≫ p = p ∧ (X ∈ I → i ≫ p = 𝟙 X ∧ ∀ a b w, Pair K ν S a b w → rank (ψ (p ≫ a ≫ i)) = w) := by
    by_cases m : X ∈ I; swap; exact ⟨0, 0, by simp [m]⟩
    obtain ⟨_, ⟨e⟩⟩ := e X m
    exact ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp, fun _ => ⟨by simp, fun _ _ _ t => (t.extend e).elim (r _ · _)⟩⟩
  choose i q qi k using part
  choose T u v uv vu using fun X => IsIdempotentComplete.idempotents_split Y (ψ (q X ≫ i X)) (by simp [mul, reassoc_of% qi])
  refine ⟨D, T, fun {X Z} => .mk' (fun f => u X ≫ ψ (q X ≫ f ≫ i Z) ≫ v Z) (by simp), o, by simp [← vu, uv],
    fun f g m => by simp [reassoc_of% vu, reassoc_of% mul, reassoc_of% (k _ m).1], by simp [s], fun X m a b w t => .trans ?_ ((k X m).2 a b w t)⟩
  have := mono_of_mono_fac (uv X); have := epi_of_epi_fac (uv X)
  rw [← rank_comp_mono _ (u X), ← rank_epi_comp (v X)]; congr 1
  simp [vu, reassoc_of% vu, mul, reassoc_of% (k _ m).1]

end Brackets

open Brackets in
theorem Fld.Embeds.exists_functor {R : Type} [OpField R] (h : F.Embeds R)
    (H : ∀ r, ∃ (D : LenCat K) (B : (Fin r → 𝓛) ⥤ D), IsBracket Λ K ν S B 1 ∧ Nonempty (R →+* End B)) :
    ∃ (D : LenCat K) (T : 𝓛 ⥤ D) (_ : T.Additive), D.Over F ∧ (∀ (a : Λ) {X Y} (f : X ⟶ Y), T.map (a • f) = algebraMap Λ K a • T.map f) ∧
      (∀ E, len (T.obj E) = ν E) ∧ ∀ s ∈ S, (s.map T).ShortExact := by
  classical
  have := hasBinaryBiproducts_of_finite_biproducts 𝓛
  have M : HasModel K ν S := let ⟨_, _, b, _⟩ := H 1; b.hasModel
  obtain ⟨D, T, _, o, s, r⟩ : ∃ (D : LenCat K) (T : 𝓛 ⥤ D) (_ : T.Additive), D.Over F ∧ (∀ (a : Λ) {X Y} (f : X ⟶ Y), T.map (a • f) = algebraMap Λ K a • T.map f) ∧
      ∀ {X} {a b : X ⟶ X} {w}, Pair K ν S a b w → rank (T.map a) = w := by
    choose D T m o one comp s r using exists_stage h H
    obtain ⟨𝒰, ev⟩ : ∃ 𝒰 : Ultrafilter (Finset 𝓛), ∀ X : 𝓛, ∀ᶠ I : Finset 𝓛 in 𝒰, X ∈ I :=
      ⟨.of atTop, fun X => Ultrafilter.of_le _ ((eventually_ge_atTop {X}).mono (by simp))⟩
    let V (X : 𝓛) : BddFamily 𝒰 fun I => D I := ⟨(T · X), ν X, (ev X).mono fun I n => by rw [← r I X n _ _ _ (pair_id X), one, rank_id]⟩
    let v {X Y : 𝓛} (f : X ⟶ Y) : V X ⟶ V Y := BddFamily.homMk (m · f)
    let Q := NullSerreQuotient.Q (BddFamily 𝒰 fun I => D I)
    refine ⟨.ultra 𝒰 D, ⟨fun X => Q.obj (V X), fun f => Q.map (v f), fun X => .trans (congrArg Q.map (BddFamily.hom_ext (g := 𝟙 (V X)) (one · X))) (Q.map_id _), fun f g => ?_⟩,
      ⟨.trans (congrArg Q.map (BddFamily.hom_ext fun I => (m I).map_add ..)) Q.map_add⟩, .ultra 𝒰 o,
      fun a _ _ f => .trans (congrArg Q.map (BddFamily.hom_ext (g := algebraMap Λ K a • v f) (s · a f))) (Q.map_smul ..), fun {X a _ _} t => (NullSerreQuotient.rank_map (v a)).trans ?_⟩
    · exact .trans (Ultra.map_eq_iff.2 (tendsto_const_nhds.congr' ((ev _).mono fun I n => (rank_eq_zero_iff.2 (sub_eq_zero.2 (comp I f g n))).symm))) (Q.map_comp ..)
    exact tendsto_nhds_unique (BddFamily.tendsto_rank _) (tendsto_const_nhds.congr' ((ev X).mono fun I n => (r I X n _ _ _ t).symm))
  have l (X) : len (T.obj X) = ν X := by simpa using r (pair_id X)
  refine ⟨D, T, ‹_›, o, s, l, fun s m => ?_⟩
  have e := r (pair_diff m)
  rw [T.map_add, T.map_comp, T.map_comp s.f, T.map_comp biprod.fst, T.map_comp s.g] at e
  replace e := e.ge.trans ((rank_add_le ..).trans (add_le_add (rank_comp_comp_le ..) (rank_comp_comp_le ..)))
  have f : rank (T.map s.f) = len (T.obj s.X₁) := by linarith [rank_le_src (T.map s.f), rank_le_tgt (T.map s.g), l s.X₁, l s.X₃]
  have g : rank (T.map s.g) = len (T.obj s.X₃) := by linarith [rank_le_tgt (T.map s.g), l s.X₁, l s.X₃]
  exact .mk' ((exact_iff_len _).2 (show len (T.obj _) = rank (T.map _) + rank (T.map _) by rw [f, g, l, l, l, M.add m])) ((mono_iff_rank _).2 f) ((epi_iff_rank _).2 g)

variable (F) (k : Type) [Field k] [Fact p.Prime] [CharP k p]

def Fld.spaces : LenCat k :=
  letI := (F.exists_scalars k).choose_spec.choose; letI := (F.exists_scalars k).choose_spec.choose_spec.choose
  Space k (F.exists_scalars k).choose

theorem Fld.spaces_eq : ∃ (R : Type) (_ : OpField R) (_ : Algebra k R), F.Embeds R ∧ F.spaces k = Space k R :=
  ⟨_, _, _, (F.exists_scalars k).choose_spec.choose_spec.choose_spec, rfl⟩

theorem Fld.spaces_over : (F.spaces k).Over F := let ⟨_, _, _, h, e⟩ := F.spaces_eq k; e ▸ h.over

theorem Fld.exists_functor (H : ∀ r, ∃ (D : LenCat K) (B : (Fin r → 𝓛) ⥤ F.spaces k ⥤ D), (∀ E, (B.obj E).Additive) ∧
      ∀ W, IsBracket Λ K ν S (B.flip.obj W) (len W)) :
    ∃ (D : LenCat K) (T : 𝓛 ⥤ D) (_ : T.Additive), D.Over F ∧ (∀ (a : Λ) {X Y} (f : X ⟶ Y), T.map (a • f) = algebraMap Λ K a • T.map f) ∧
      (∀ E, len (T.obj E) = ν E) ∧ ∀ s ∈ S, (s.map T).ShortExact := by
  obtain ⟨R, _, _, h, e⟩ := F.spaces_eq k
  rw [e] at H
  refine h.exists_functor fun r => ?_
  obtain ⟨D, B, a, b⟩ := H r
  exact ⟨D, _, Space.len_W (K := k) (R := R) ▸ b (Space.W k R),
    ⟨.comp (.mk' (B.flip.mapEnd _) fun _ _ => NatTrans.ext (funext fun E => (B.obj E).map_add)) (Space.op k).toRingHom⟩⟩

end RamanujanBound
