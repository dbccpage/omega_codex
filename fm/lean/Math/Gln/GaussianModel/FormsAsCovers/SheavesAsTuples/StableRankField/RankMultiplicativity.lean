import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.FormulaIndependence

noncomputable section

namespace FormsAsCovers.Tuples.Stab
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open RamanujanBound.DeFinettiTheory (stable stable_graph)

structure Free {N : Lin} [Ranked N] (x y : Op N) : Prop where
  commute : Commute x y
  mul : ‖x * y‖ = ‖x‖ * ‖y‖
  ker : rk (x.ker ⊓ y.ker) = (1 - ‖x‖) * (1 - ‖y‖)
  range : rk (x.range ⊓ y.range) = ‖x‖ * ‖y‖

namespace Free
variable {N N' : Lin} [Ranked N] [Ranked N'] {x y : Op N}

theorem pure_ker (h : Free x y) : Pure y x.ker := ⟨keeps_ker h.commute.symm, by simpa using h.ker, by
  have := rk_ker_add_img x y.range; simp [img_range, h.mul] at this; rw [inf_comm, Op.rk_ker]; linarith⟩

theorem pure_range (h : Free x y) : Pure y x.range := ⟨keeps_image h.commute.symm, by
  have := rk_ker_add_img y x.range; simp [img_range, ← h.commute.eq, h.mul] at this ⊢; linarith, h.range⟩

theorem of_map (i : Emb N N') (h : Free (Op.mapHom i.toHom x) (Op.mapHom i.toHom y)) : Free x y :=
  have n (x) : ‖Op.mapHom i.toHom x‖ = ‖x‖ := by simp [← Op.rk_range]
  ⟨RamanujanBound.DeFinettiTheory.map_injective i (by simpa only [← map_mul] using! h.commute.eq), by simpa only [← map_mul, n] using h.mul,
    by rw [← n x, ← n y, ← h.ker, ← i.rk_eq]; simp, by rw [← n x, ← n y, ← h.range, ← i.rk_eq]; simp⟩

end Free

variable {F : Lin} [Sited F] {ι κ : Type}

local instance instMulActionSymSubOfFinite [Finite ι] : MulAction Laurent.Sym (F.Sub ι) := { smul g X := perm g X, one_smul := perm_one, mul_smul := perm_mul }
local instance instNominalSub [Finite ι] : Nominal (F.Sub ι) := ⟨on_univ⟩

structure Generates (B : Subring (Op F)) : Prop where
  smul (g : Laurent.Sym) {x} : x ∈ B → g • x ∈ B
  all {ι : Type} [Finite ι] (X : F.Sub ι) : formula B.subtype X
  units (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : ∃ E : MatrixUnits ι (Op F), ∀ i j, E.e i j ∈ B
  free {x y} : x ∈ B → y ∈ B → x ⫫ y → Free x y

namespace Generates
variable {B : Subring (Op F)} (h : Generates B) {γ : Type} [MulAction Laurent.Sym γ] {z : γ}
include h

theorem fresh_units [Nominal γ] (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (z : γ) :
    ∃ E : MatrixUnits ι (Op F), (∀ i j, E.e i j ∈ B) ∧ E.e ⫫ z := by
  obtain ⟨E, m⟩ := h.units ι
  obtain ⟨g, a⟩ := exists_apart_copy E.e z
  exact ⟨E.map (MulSemiringAction.toRingHom _ _ g), fun i j => h.smul g (m i j), a⟩

theorem fresh_formula [Finite ι] {X : F.Sub ι} (a : X ⫫ z) :
    ∃ (α κ : Type) (_ : Fintype α) (_ : Fintype κ) (M : κ → α → Op F) (f : _), (∀ k i, M k i ∈ B) ∧ M ⫫ z ∧ X = (Op.null M).map f := by
  obtain ⟨α, _, f, _, ⟨κ, _, M, rfl⟩, e⟩ := h.all X
  obtain ⟨g, fix, a⟩ := a.exists_copy fun k i => (M k i).1
  refine ⟨α, κ, ‹_›, ‹_›, _, f, fun k i => h.smul g (M k i).2, a, fix.symm.trans ?_⟩
  change perm g X = _; rw [e, Hom.map_map, map_null]; rfl

theorem stable [Finite ι] {X : F.Sub ι} {x} (m : x ∈ B) (a : x ⫫ X) : stable x X := by
  obtain ⟨_, _, _, _, M, f, n, b, rfl⟩ := h.fresh_formula a.symm
  exact Class.map _ (Op.null_mem fun k i => stable_graph.2 (h.free m (n k i) ((b.apply k).apply i).symm).commute)

theorem of_pure {Z X : F.Sub Unit} [Nominal γ] (a : X ⫫ z) (p : ∀ x ∈ B, x ⫫ z → Pure x Z) : rk (Z ⊓ X) = rk Z * rk X := by
  classical
  obtain ⟨α, κ, _, _, M, f, n, d, rfl⟩ := h.fresh_formula a
  obtain ⟨E, m, b⟩ := h.fresh_units (Option (κ ⊕ α)) (M, z)
  replace b i j := apart_prod.1 ((b.apply i).apply j)
  let C : Subring (Op F) := ⟨⟨⟨⟨{x | x ⫫ z}, fun a b => a.of₂ b (by simp +contextual)⟩, Laurent.Apart.of_fixed smul_one⟩,
    fun a b => Laurent.Apart.of₂ a b (by simp +contextual), Laurent.Apart.of_fixed smul_zero⟩, fun a => Laurent.Apart.of a (by simp)⟩
  exact rk_inf_formula E (fun i j k l => (h.free (m i j) (n k l) (((b i j).1.symm.apply k).apply l).symm).commute) (B := B ⊓ C)
    (fun i j => ⟨m i j, (b i j).2⟩) (fun k i => ⟨n k i, (d.apply k).apply i⟩) (fun x m => p x m.1 m.2) f

theorem rk_inf {Z X : F.Sub Unit} (a : X ⫫ Z) : rk (Z ⊓ X) = rk Z * rk X := h.of_pure a fun x m a =>
  ⟨stable_iff_keeps.1 (h.stable m a), by rw [inf_comm, mul_comm]; exact h.of_pure a.symm fun y n b => (h.free m n b.symm).pure_ker,
    by rw [inf_comm, mul_comm]; exact h.of_pure a.symm fun y n b => (h.free m n b.symm).pure_range⟩

theorem rk_tens [Finite ι] [Finite κ] {S : Set Site} {X : F.Sub ι} {Y : F.Sub κ} (o : On S X) (o' : On Sᶜ Y) : rk (X.tens Y) = rk X * rk Y := by
  classical
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  have zero {ι : Type} [Finite ι] [IsEmpty ι] (X : F.Sub ι) : rk X = 0 := le_antisymm (by simpa using rk_le_card X) (rk_nonneg _)
  cases isEmpty_or_nonempty ι; · rw [zero, zero X, zero_mul]
  cases isEmpty_or_nonempty κ; · rw [zero, zero Y, mul_zero]
  have xy : X ⫫ Y := ⟨S, o, o'⟩
  obtain ⟨E, m, a⟩ := h.fresh_units ι (X, Y)
  obtain ⟨G, n, b⟩ := h.fresh_units κ ((X, Y), E.e)
  simp only [apart_prod] at a b
  have c i j k l := (h.free (m i j) (n k l) ((((b.2.apply k).apply l).symm.apply i).apply j)).commute
  have c' i j k l x : E.e i j (G.e k l x) = G.e k l (E.e i j x) := DFunLike.congr_fun (c i j k l).eq x
  have ex i j := h.stable (m i j) ((a.1.apply i).apply j); have ey i j := h.stable (m i j) ((a.2.apply i).apply j)
  have gx i j := h.stable (n i j) ((b.1.1.apply i).apply j); have gy i j := h.stable (n i j) ((b.1.2.apply i).apply j)
  have eq : (E.prod G c).pk (X.tens Y) = E.pk X ⊓ G.pk Y := Lin.Sub.ext fun v => by
    simp only [MatrixUnits.mem_matrixUnitPullback, mem_tens, mem_inf, MatrixUnits.prod_e, Op.mul_apply, Prod.forall]
    refine ⟨fun m => ⟨fun a => ?_, fun b => ?_⟩, fun m a b => ⟨fun k => by simpa only [c'] using gx b k _ (m.1 a), fun i => ey a i _ (m.2 b)⟩⟩
    · simpa [Finset.sum_fn, c'] using sum_mem (t := .univ) fun b _ => (m a b).1 b
    · simpa [Finset.sum_fn] using sum_mem (t := .univ) fun a _ => (m a b).2 a
  obtain ⟨T, p, q⟩ : (G.e, Y) ⫫ (E.e, X) := by simp only [apart_prod, prod_apart]; exact ⟨⟨b.2, a.2.symm⟩, b.1.1, xy.symm⟩
  rw [lies_prod] at p q
  rw [(E.prod G c).rank_eq_card_mul_rank_matrixUnitPullback fun p q x m => (Class.tens _ (ex p.1 q.1) (ey _ _)) _ ((Class.tens _ (gx p.2 q.2) (gy _ _)) x m), eq, E.rank_eq_card_mul_rank_matrixUnitPullback ex, G.rank_eq_card_mul_rank_matrixUnitPullback gy,
    h.rk_inf ⟨T, G.matrixUnitPullback_mem (P := On T) (fun i j => Op.lies_iff.1 ((p.1.apply i).apply j)) p.2,
      E.matrixUnitPullback_mem (P := On Tᶜ) (fun i j => Op.lies_iff.1 ((q.1.apply i).apply j)) q.2⟩]
  simp; ring

end Generates

end FormsAsCovers.Tuples.Stab
