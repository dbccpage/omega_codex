import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Functor
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Factors
import Gln.GaussianModel.RationalPoints.Construction.Restriction.Quadratic

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Spot
open Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U ι κ : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] [Finite κ] {σ : Spot c U} {A B : L.Sub ι} {X Y : ℕ → L.Sub ι} {s t : Finset ℕ} {T : Set Site}
variable [c.spectrum.Growth] {X' : ℕ → L.Sub ι} {A' : L.Sub ι} {u b : ℝ}
open Peel Finset Filter Topology

section
variable {τ : Type} [Fintype τ] (p : τ → ℝ) (pos : ∀ i, 0 < p i) (v : τ → U) (φ : τ → c.spectrum.N)

private abbrev old (σ : Spot c U) : Peel.Mixture c τ := ⟨p, fun i => σ.P.probe (v i), pos⟩
private abbrev twisted (σ : Spot c U) : Peel.Mixture c τ := ⟨p, fun i => Function.update (σ.P.probe (v i)) σ.F (φ i), pos⟩

private theorem bounds_point {m} (h : σ.Has A) (h' : σ.Has A') (y : σ.Has B) (f : σ.P.Fin A) (f' : σ.P.Fin A') (g : σ.P.Fin B) (l : A ≤ A') (n : 0 ≤ b) (k)
    (H : Bounds (degreeOn ι σ.P.vars σ.S (σ.old p pos v)) A A' B u b m) :
    Bounds (σ.vars.mix ι (σ.twisted p pos v φ)) (σ.point k A) (σ.point k A') (σ.point k B) u b (σ.unit * m) := by
  let P := σ.old p pos v
  have mem {A : L.Sub ι} (h : σ.Has A) (f : σ.P.Fin A) : (degreeOn ι σ.P.vars σ.S P).C A := ⟨Vars.mix_C.2 ⟨h.sh, h.le_ambient_pow, fun _ => f.fin _⟩, h.on⟩
  have val {A : L.Sub ι} (h : σ.Has A) (f : σ.P.Fin A) : (degreeOn ι σ.wide σ.F.sitesᶜ P).C (σ.val k A) :=
    ⟨Vars.mix_C.2 ⟨h.sh_val k, h.val_le k, fun _ => h.fin_val k (σ.P.subq _).1 (f.fin _)⟩, h.off_val k⟩
  have p₁ := point_tr (ι := ι) P σ.subset (σ.fits_list k) σ.good.general
  rw [σ.wide_list] at p₁
  have p₂ := point_const (ι := ι) (V := σ.wide) P σ.subset (σ.coef_residue k).1 (on_residue σ.pole_off k) fun e => by simpa [e, rk_bot] using σ.rk_residue k
  have H := (H.point p₁ (mem h f) (mem h' f') (mem y g) l n).point p₂ (p₁.mem (mem h f)) (p₁.mem (mem h' f')) (p₁.mem (mem y g))
    ((σ.tr k).mono h.moves h'.moves l) n
  rw [show σ.unit * m = σ.grid.ε / σ.F.width * (rk (σ.residue k) * (1 * m)) by rw [rk_residue, unit]; ring]
  refine Bounds.point (X := σ.val k A) (X' := σ.val k A') (Y := σ.val k B) (φ := fun X => (σ.grid.J k σ.F ⊓ σ.vars.amb).pow ι ⊔ X ⊓ (σ.F.T σ.w).pow ι)
    (fun E e lo hi => ?_) (point_grid (V := σ.wide) P σ.new.disjoint.subset_compl_right σ.new disjoint_compl_left σ.good σ.lt_w k φ)
    (val h f) (val h' f') (val y g) (h.val_mono k h' l) n
  have cut {A : L.Sub ι} (h : σ.Has A) : σ.val k A ⊓ (σ.residue k).pow ι ≤ σ.tr k A ⊓ (σ.residue k).pow ι := inf_le_inf_right _ (sup_le (h.le_tr k) inf_le_left)
  have c := (p₂.mem (p₁.mem (mem h' f'))).1
  have tl := (σ.tr k).mono h.moves h'.moves l
  have top : E ⊔ σ.tr k A' ⊓ (σ.residue k).pow ι = σ.val k A' := by unfold Spot.val at lo hi ⊢; order
  have a := H (E ⊓ (σ.tr k A' ⊓ (σ.residue k).pow ι)) ⟨Deg.inf _ e.1 c, by order⟩ (by unfold Spot.val at lo; order) inf_le_right
  have s := Deg.super _ e.1 c
  have r := rk_sup_add_inf E (σ.tr k A' ⊓ (σ.residue k).pow ι)
  have x : exc (E ⊓ (σ.tr k A' ⊓ (σ.residue k).pow ι)) (σ.tr k B ⊓ (σ.residue k).pow ι) ≤ exc E (σ.val k B) :=
    (excess_mono₃ (inf_le_inf_left _ inf_le_right) (cut y)).trans (excess_inf_right_le ..)
  have S {E} (o : On σ.S E) (i) (q : σ.wide.IsFiniteDegreeSubquotient (σ.P.probe (v i)) E (σ.tr k A)) := (splits_const (σ.coef_residue k) q (h.subquotient_translate k h' (f.isSubbundlePair_of_fin f' l _)) σ.subset
    (on_residue σ.pole_off k) o (h.on_tr k) (h'.on_tr k)).deg_eq
  have d : (σ.wide.mix ι P).d (σ.val k A') - (σ.wide.mix ι P).d (σ.val k A) =
      (σ.wide.mix ι P).d (σ.tr k A' ⊓ (σ.residue k).pow ι) - (σ.wide.mix ι P).d (σ.tr k A ⊓ (σ.residue k).pow ι) := by
    simp only [Vars.mix_d, ← sum_sub_distrib, ← mul_sub]
    refine sum_congr rfl fun i _ => congrArg _ ?_
    have q := σ.has_bot.subquotient_translate k h (σ.P.fin_bot.isSubbundlePair_of_fin f h.bot_le (v i))
    simpa only [bot_sup_eq, Spot.val] using (S (σ.has_bot.on_tr k) i q).trans (S (Class.bot _) i ⟨Class.bot _, q.2, bot_le, q.le_ambient_pow⟩).symm
  rw [top] at s r
  rw [h'.rk_val, rk_inf_pow (h'.indep_tr k), PartialRankEmbedding.rk_eq _ h'.moves] at r
  rw [rk_inf_pow (h.indep_tr k), PartialRankEmbedding.rk_eq _ h.moves] at a
  simp only [Deg.restrict, h.rk_val, Piece.rk, rk_residue] at a r ⊢
  linear_combination a + s + d + b * x - u * r

private theorem bounds_values {m : ℕ → ℝ} (r : σ.Room s) (h : ∀ k, σ.Has (X k)) (h' : ∀ k, σ.Has (X' k)) (y : ∀ k, σ.Has (Y k)) (f : ∀ k, σ.P.Fin (X k))
    (f' : ∀ k, σ.P.Fin (X' k)) (g : ∀ k, σ.P.Fin (Y k)) (l : ∀ k, X k ≤ X' k) (n : 0 ≤ b)
    (H : ∀ k ∈ s, Bounds (degreeOn ι σ.P.vars σ.S (σ.old p pos v)) (X k) (X' k) (Y k) u b (m k)) :
    Bounds (σ.vars.mix ι (σ.twisted p pos v φ)) (σ.values s X) (σ.values s X') (σ.values s Y) u b (σ.unit * ∑ k ∈ s, m k) := by
  intro E e lo hi
  set Q := σ.vars.mix ι (σ.twisted p pos v φ)
  have mem t : Q.C (σ.values t X) := Vars.mix_C.2 ⟨sh_values h, values_le_ambient_pow, fun _ => fin_values h (fun k => (f k).fin _) _⟩
  let J (E : L.Sub ι) := Q.d E + u * rk E - b * exc E (σ.values s Y)
  suffices ∀ t ⊆ s, J E - J (E ⊓ σ.values t X) ≤ σ.unit * ∑ k ∈ t, (m k + b * exc (X k) (Y k)) by
    have := this s subset_rfl
    simp only [inf_eq_right.2 lo, J, excess_values_eq_unit_mul_sum h y r, sum_add_distrib, ← mul_sum] at this; linarith
  refine Finset.induction (fun _ => ?_) fun k t new ih sub => ?_
  · rw [inf_eq_left.2 (show E ≤ σ.values ∅ X from le_inf (hi.trans values_le_ambient_pow) le_top)]; simp
  obtain ⟨ks, sub⟩ := insert_subset_iff.1 sub
  have one {X : ℕ → L.Sub ι} (h : ∀ k, σ.Has (X k)) : σ.point k (X k) = σ.values {k} X := by rw [(h k).point_eq, values_eq h, inf_singleton]
  have part := singleton_subset_iff.2 ks
  have a := bounds_point p pos v φ (h k) (h' k) (y k) (f k) (f' k) (g k) (l k) n k (H k ks)
  rw [one h, one h', one y] at a
  have c := Q.inf e (mem t)
  have a := a _ (Q.sup c (mem {k})) le_sup_right (sup_le (inf_le_left.trans (hi.trans (values_anti part))) (values_mono h h' fun k _ => l k))
  rw [sum_insert new, insert_eq, union_comm, values_union, ← inf_assoc]
  have ih := ih sub
  generalize E ⊓ σ.values t X = T at *
  have x : exc (T ⊓ σ.values {k} X) (σ.values s Y) + exc (T ⊔ σ.values {k} X) (σ.values {k} Y) ≤ exc T (σ.values s Y) + exc (σ.values {k} X) (σ.values {k} Y) := by
    have := values_anti (σ := σ) (X := Y) part
    generalize σ.values {k} X = P, σ.values s Y = V, σ.values {k} Y = V' at this
    simp only [excess_eq_rank_sub_rank_inf₂]
    linarith [rk_sup_add_inf T P, rk_sup_add_inf (T ⊓ V) (P ⊓ V'), rk_mono (show T ⊓ V ⊔ P ⊓ V' ≤ (T ⊔ P) ⊓ V' by order),
      rk_mono (show T ⊓ V ⊓ (P ⊓ V') ≤ T ⊓ P ⊓ V by order)]
  rw [excess_values_eq_unit_mul_sum h y (r.mono part), sum_singleton] at x
  simp only [J] at ih ⊢
  linear_combination ih + a + Q.super c (mem {k}) + b * x - u * rk_sup_add_inf T (σ.values {k} X)

end

theorem descend [FiniteDimensional ℝ U] {m : ℕ → ℝ} {v : U} {E : L.Sub ι} (r : σ.Room s) (h : ∀ k, σ.Has (X k)) (h' : ∀ k, σ.Has (X' k)) (y : ∀ k, σ.Has (Y k))
    (f : ∀ k, σ.P.Fin (X k)) (f' : ∀ k, σ.P.Fin (X' k)) (g : ∀ k, σ.P.Fin (Y k)) (l : ∀ k, X k ≤ X' k) (n : 0 ≤ b)
    (H : ∀ k ∈ s, ∀ E, σ.Has E → σ.P.Fin E → X k ≤ E → E ≤ X' k →
      σ.P.vars.deg (σ.P.probe v) E - σ.P.vars.deg (σ.P.probe v) (X k) + u * (rk E - rk (X k)) - b * exc E (Y k) ≤ m k)
    (φ : U → c.spectrum.N) (e : ∀ x, σ.vars.Fin (Function.update (σ.P.probe x) σ.F (φ x)) E) (lo : σ.values s X ≤ E) (hi : E ≤ σ.values s X') :
    σ.vars.deg (Function.update (σ.P.probe v) σ.F (φ v)) E - σ.vars.deg (Function.update (σ.P.probe v) σ.F (φ v)) (σ.values s X) +
      u * (rk E - rk (σ.values s X)) - b * exc E (σ.values s Y) ≤ σ.unit * ∑ k ∈ s, m k := by
  let x := Module.finBasis ℝ U
  let d (E : L.Sub ι) := ∑ i, σ.vars.deg (Function.update (σ.P.probe (x i)) σ.F (φ (x i))) E
  let C := d (σ.values s X) - d E - σ.unit * ∑ k ∈ s, ∑ i, σ.P.vars.deg (σ.P.probe (x i)) (X k)
  have t : Tendsto (fun δ => σ.unit * ∑ k ∈ s, m k + δ * C) (𝓝[>] 0) (𝓝 (σ.unit * ∑ k ∈ s, m k)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine ge_of_tendsto t (eventually_nhdsWithin_of_forall fun δ (p : 0 < δ) => ?_)
  let z (i : Option _) : U := i.elim v x
  have a := bounds_values (u := u) (m := fun k => m k - δ * ∑ i, σ.P.vars.deg (σ.P.probe (x i)) (X k)) (·.elim 1 fun _ => δ) (by simp [Option.forall, p]) z (φ <| z ·)
    r h h' y f f' g l n (fun k ks E c lo hi => ?_) E (Vars.mix_C.2 ⟨(e 0).1, hi.trans values_le_ambient_pow, fun _ => e _⟩) lo hi
  · simp only [Vars.mix_d, Fintype.sum_option, z, Option.elim, ← mul_sum, sum_sub_distrib] at a
    simp only [C, d]; linarith
  obtain ⟨sh, amb, fin⟩ := Vars.mix_C.1 c.1
  have has : σ.P.Has E := ⟨sh, (h k).bot_le.trans lo, hi.trans (h' k).le_top⟩
  have gen : Probe.span (Set.range x) = ⊤ := top_unique (x.span_eq ▸ Submodule.span_le.2 Probe.subset_span)
  have a := H k ks E ⟨has, c.2⟩ ⟨has, fun v => (Vars.quadratic σ.P.probe sh amb gen (Set.forall_mem_range.2 fun i => fin (some i)) v).1⟩ lo hi
  have neg := mul_nonpos_of_nonneg_of_nonpos p.le (sum_nonpos (s := univ) fun i _ => Vars.deg_nonpos (fin (some i)) amb)
  simp only [Deg.restrict, Vars.mix_d, Fintype.sum_option, z, Option.elim, ← mul_sum] at neg ⊢; linarith

end Spot

namespace Master
open Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {W : Stages c U I} {M : Master W} {s : M.Part} {i : M.Index I} {j : (W i.1).J}
  {X X' Y : ℕ → L.Sub ι} {E : L.Sub ι} {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N] {u b : ℝ} {m : ℕ → ℝ} {p : U × N}

theorem descend (r : (M.spot i j).Room (s i j)) (h : ∀ k, (M.spot i j).Has (X k)) (h' : ∀ k, (M.spot i j).Has (X' k)) (y : ∀ k, (M.spot i j).Has (Y k))
    (f : ∀ k, (W i.1 j).Fin (X k)) (f' : ∀ k, (W i.1 j).Fin (X' k)) (g : ∀ k, (W i.1 j).Fin (Y k)) (l : ∀ k, X k ≤ X' k) (n : 0 ≤ b)
    (H : ∀ k ∈ s i j, ∀ E, (M.spot i j).Has E → (W i.1 j).Fin E → X k ≤ E → E ≤ X' k → u * (W i.1 j).rk E - (W i.1 j).ht p.1 E - b * exc E (Y k) ≤ m k)
    (e : (M.piece N s i j).Fin E) (lo : (M.spot i j).values (s i j) X ≤ E) (hi : E ≤ (M.spot i j).values (s i j) X') :
    u * (M.piece N s i j).rk E - (M.piece N s i j).ht p E - b * exc E ((M.spot i j).values (s i j) Y) ≤ (M.spot i j).unit * ∑ k ∈ s i j, m k := by
  have a := Spot.descend (v := p.1) (u := u - (W i.1 j).form p.1) (m := fun k => m k - u * (W i.1 j).rk (X k) + (W i.1 j).ht p.1 (X k)) r h h' y f f' g l n
    (fun k ks E h f lo hi => by have := H k ks E h f lo hi; simp only [Piece.ht, Piece.rk] at this ⊢; linarith)
    (fun x => p.2 - (M.round i.1 j).kappaMap M.x x) (fun x => by simpa only [Spot.testMap_eq_update] using e.fin (x, p.2)) lo hi
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, mul_add, mul_sub (Spot.unit _), mul_left_comm, ← piece_rk N r h, ← piece_ht N r h f] at a
  simp only [Piece.ht, Piece.rk, Spot.testMap_eq_update, Form.comap_apply, ShiftEquivariantMap.fst_apply] at a ⊢; linarith

end GaussianFoundations.Points.Construction.Flat.Master
