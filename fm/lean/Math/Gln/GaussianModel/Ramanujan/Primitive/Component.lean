import Gln.GaussianModel.Ramanujan.Primitive.LatticeCount
import Gln.GaussianModel.Ramanujan.Primitive.SupersingularCycles
import Gln.GaussianModel.Ramanujan.Primitive.PlueckerCoordinates
import Gln.GaussianModel.Ramanujan.Primitive.PrincipalDivisor
import Gln.GaussianModel.Ramanujan.Primitive.PlueckerZeros

noncomputable section

namespace RamanujanBound.Primitive

open Variety Tube RamanujanBound.Lat Matrix
open scoped MatrixGroups

variable {𝔖 : Setup} {Γ : Subgroup SL(𝔖.m + 1, 𝔖.F.K)} (C : 𝔖.Carrier Γ) {I : Finset 𝔖.N} (P : 𝔖.Part I)
  {A B A' B' Λ : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1)} {z : Pair 𝔖.F 𝔖.k (𝔖.m + 1)} {w w' : 𝔖.Frames I 𝔖.k}

theorem exists_factor (w : 𝔖.Frames I 𝔖.k) (t : 𝔖.kˣ) : ∃ w', w.Same w' ∧ w.factor w' = t := by
  have keeps (J : Finset 𝔖.N) (d : 𝔖.N → 𝔖.k) : Keeps J (diagonal d) := fun i n j m => diagonal_apply_ne _ fun e => n (e ▸ m)
  refine ⟨⟨w.A, w.B * torus fun _ => t, ?_, ?_⟩, ?_, by simp only [Frame.factor, inv_mul_cancel_left, inv_mul_cancel]; simp [torus_val]⟩
  · rw [_root_.mul_inv_rev, Units.val_mul, mul_assoc]; exact (keeps _ _).mul w.upper
  · convert w.lower.mul (keeps I fun _ => t ^ 𝔖.r') using 1
    rw [mul_assoc]; congr 1; ext; simp [torus_val, mul_pow]
  · constructor <;> simp only [inv_mul_cancel_left, inv_mul_cancel] <;> exact keeps _ _

theorem on_pair (w : 𝔖.Frames I 𝔖.k) : (P.pair w).LiesOnComponent₂ (P.g • std ..) := P.range_pair.1 ⟨w, rfl⟩

theorem exists_val_ne {a : C.X.A} (h : a ∉ (C.unif.pt (P.pair w)).ideal) : ∃ w', w.Same w' ∧ C.val P w' a ≠ 0 := by
  contrapose! h
  let χ (g : C.X.G) : 𝔖.kˣ →* 𝔖.k := (Units.coeHom _).comp (zpowGroupHom ((𝔖.m + 1 : ℕ) * C.weight g))
  have inj : χ.Injective := fun g g' e => C.weight_injective <| by_contra fun ne => by
    obtain ⟨c, hc⟩ := ({0, 1} : Set 𝔖.k).toFinite.exists_notMem
    have pos := Int.natAbs_pos.2 (mul_ne_zero (Nat.cast_ne_zero.2 𝔖.m.succ_ne_zero) (sub_ne_zero.2 ne))
    obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c pos
    have t0 : t ≠ 0 := ne_zero_pow pos.ne' fun e => hc (.inl e)
    refine hc (.inr (congrArg Units.val (pow_natAbs_eq_one (a := Units.mk0 t t0) |>.2 ?_)))
    rw [mul_sub, _root_.zpow_sub, mul_inv_eq_one]
    exact Units.ext congr($e _)
  have := linearIndependent_iff'.1 ((linearIndependent_monoidHom 𝔖.kˣ 𝔖.k).comp χ inj) (C.X.O.degrees a) (fun g => C.val P w (C.X.O.proj g a)) <|
    funext fun t => by
      obtain ⟨w', s, e⟩ := exists_factor w t
      refine .trans ?_ ((congrArg _ (C.X.O.sum_proj a)).trans (h w' s))
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun g _ => .trans ?_ (C.val_same P ⟨g, _, C.X.O.proj_mem g a⟩ s).symm
      rw [e, ← zpow_natCast, ← _root_.zpow_mul, ← Units.val_zpow_eq_zpow_val]; exact mul_comm ..
  refine C.X.O.mem_of_proj_mem fun g => ?_
  by_cases m : g ∈ C.X.O.degrees a
  · exact (C.mem_pt_pair P ⟨g, _, C.X.O.proj_mem g a⟩).2 (this g m)
  · simp_all

variable [IsSmallLattice Γ]

theorem generic_le_pt (h : A.Window B) (on : z.LiesOnComponent₂ Λ) (a : Λ.scale 1 ≤ A) (b : B ≤ Λ) : C.generic A B ≤ C.unif.pt z ↔ z.Between A B := by
  rw [C.generic_le_iff h, C.unif.pt_mem_image h.scale]
  refine ⟨fun ⟨γ, e⟩ => ?_, fun e => ⟨1, by simpa⟩⟩
  obtain rfl : γ = 1 := Uniformisation.eq_of_on (e.mono a b) (by simpa)
  simpa using e

theorem window_of_between (h : z.Between A B) (s : B.scale 1 ≤ A) : A.Window B := ⟨h.le, s, h.level_le, h.le_level⟩

theorem window_part : ((P.g • std 𝔖.F.O 𝔖.F.K (𝔖.m + 1)).scale 1).Window (P.g • std 𝔖.F.O 𝔖.F.K (𝔖.m + 1)) := by
  have := P.level
  have := (Finset.card_lt_univ_of_notMem P.zero).trans_eq (Fintype.card_fin _)
  exact ⟨scale_one_le_self .., le_rfl, by rw [level_scale]; omega, by omega⟩

theorem covers : Covers (C.placing P) (C.generic ((P.g • std ..).scale 1) (P.g • std ..)) where
  atlas := C.isAtlas_placing P
  le w := (generic_le_pt C (window_part P) (on_pair P w) le_rfl le_rfl).2 (on_pair P w)
  exists_ne {y a} l n := by
    obtain ⟨z, l', n⟩ := C.unif.exists_pair (C.unif.image_subset ((C.generic_le_iff (window_part P)).1 l))
      (isClosed_zeros (.span {a})).isOpen_compl (by simpa)
    obtain ⟨γ, on⟩ := (C.unif.pt_mem_image le_rfl).1 ((C.generic_le_iff (window_part P)).1 (l.trans l'))
    obtain ⟨w, e⟩ := P.range_pair.2 on
    obtain ⟨w', s, n⟩ := exists_val_ne C P (w := w) (a := a) (by simpa [e] using n)
    exact ⟨w', by simpa [← P.pair_eq_iff.2 s, e], n⟩

theorem hasWeight_iff {g φ} : HasWeight (C.placing P) g φ ↔
    φ ∈ Frame.funs 𝔖.k 𝔖.F.p 𝔖.r' I ∧ ∀ w w' : 𝔖.Frames I 𝔖.k, w.Same w' → φ w' = (w.factor w' ^ (𝔖.m + 1)) ^ C.weight g * φ w := by
  refine and_congr_right' (forall₂_congr fun w w' => ?_)
  have pt : (C.placing P).pt w = (C.placing P).pt w' ↔ w.Same w' := by
    rw [← P.pair_eq_iff]
    refine ⟨fun e => ?_, congrArg C.unif.pt⟩
    obtain ⟨γ, m, e⟩ := C.unif.pt_eq.1 e
    rwa [Pair.eq_one_of_on m (on_pair P w) (on_pair P w) (on_pair P w) (e ▸ on_pair P w'), one_smul] at e
  rw [pt]
  refine imp_congr_right fun s => Eq.congr_right (congrArg (· * φ w) ?_)
  have (a : C.X.Form) (n : a.val ∉ ((C.placing P).pt w).ideal) : (C.placing P).scale w w' a.deg = (w.factor w' ^ (𝔖.m + 1)) ^ C.weight a.deg :=
    mul_right_cancel₀ (((C.placing P).mem_pt w a).not.1 n) (((C.placing P).val_scale a (pt.2 s)).symm.trans (C.val_same P a s))
  obtain ⟨a, b, a0, b0, d⟩ := exists_units ((C.placing P).pt w) g
  have ne : w.factor w' ≠ 0 := div_ne_zero (left_ne_zero_of_mul (pluecker_insert P.zero s.B ▸ pluecker_ne_zero s.B'))
    (left_ne_zero_of_mul (pluecker_insert P.zero s.A ▸ pluecker_ne_zero s.A'))
  rw [eq_sub_of_add_eq d.symm, AddChar.map_sub_eq_div, map_sub, zpow_sub₀ (pow_ne_zero _ ne), this a a0, this b b0]

structure IsBoundary (Λ A B : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1)) : Prop extends A.Window B where
  bot : Λ.scale 1 ≤ A
  top : B ≤ Λ
  level : B.level = A.level + 𝔖.m

theorem IsBoundary.covBy (h : IsBoundary (P.g • std ..) A B) : C.generic ((P.g • std ..).scale 1) (P.g • std ..) ⋖ C.generic A B := by
  have d := C.dim_generic h.toWindow
  have d' := C.dim_generic (window_part P)
  have := h.level
  rw [level_scale] at d'
  refine ⟨lt_of_le_of_ne ((C.generic_le_iff (window_part P)).2 ?_) fun e => by rw [e] at d'; omega, fun x a b => ?_⟩
  · exact closure_mono (Set.image_mono fun _ b => Pair.Between.mono b h.bot h.top) ((C.generic_le_iff h.toWindow).1 le_rfl)
  · have := Point.dim_lt a
    have := Point.dim_lt b
    omega

theorem IsBoundary.le_pt (h : IsBoundary (P.g • std ..) A B) : C.generic A B ≤ (C.placing P).pt w ↔ (P.pair w).Between A B :=
  generic_le_pt C h.toWindow (on_pair P w) h.bot h.top

theorem IsBoundary.eq (h : IsBoundary (P.g • std ..) A B) (h' : IsBoundary (P.g • std ..) A' B') (l : C.generic A' B' ≤ C.generic A B) :
    A = A' ∧ B = B' := by
  have sub (z : Pair 𝔖.F 𝔖.k _) (b : z.Between A B) : z.Between (A ⊔ A') (B ⊓ B') := Pair.between_sup_inf.2
    ⟨b, (generic_le_pt C h'.toWindow (b.mono h.bot h.top) h'.bot h'.top).1 (l.trans ((generic_le_pt C h.toWindow (b.mono h.bot h.top) h.bot h.top).2 b))⟩
  obtain ⟨z, b⟩ := Pair.exists_between 𝔖.k h.le h.low h.high
  have w := window_of_between (sub z b) (((scale_le_scale.2 inf_le_left).trans h.scale).trans le_sup_left)
  have d := Point.dim_anti ((C.generic_le_iff w).2 (closure_mono (Set.image_mono sub) ((C.generic_le_iff h.toWindow).1 le_rfl)))
  have := C.dim_generic w
  have := C.dim_generic h.toWindow
  have := level_mono (le_sup_left : A ≤ A ⊔ A')
  have := level_mono (le_sup_right : A' ≤ A ⊔ A')
  have := level_mono (inf_le_left : B ⊓ B' ≤ B)
  have := level_mono (inf_le_right : B ⊓ B' ≤ B')
  have := h.level
  have := h'.level
  exact ⟨(eq_of_level_le (B := A ⊔ A') le_sup_left (by omega)).trans (eq_of_level_le le_sup_right (by omega)).symm,
    (eq_of_level_le (A := B ⊓ B') inf_le_left (by omega)).symm.trans (eq_of_level_le inf_le_right (by omega))⟩

end RamanujanBound.Primitive
