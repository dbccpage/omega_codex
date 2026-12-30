import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Forms.SectionsAsFractions
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Defs

namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling Generators
open Cover.Lengths (Reads value)
open Cover.Rational (gens_trans gens_twist_sub)
open SteinbergRankThree (Bop)
open PairedFactors (dep dep_eq Weighs)
open Filling.Divisor (std)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable {n N : ℕ} [n.AtLeastTwo] {w : Fin 2 → ℝ} {θ D D' δ γ : ℝ} {ι κ : Type} [Fintype κ] {U R : Set Site}

namespace Generators
variable {K : Lin} [Tensor K] [ValuedField K]

theorem gens_pow (M Z : K.Mod Unit) : gens (M.pow κ) (Z.pow κ) = Nat.card κ * gens M Z :=
  tendsto_nhds_unique (tendsto_gens ..) (((tendsto_gens ..).const_mul _).congr fun s => by rw [← mul_div_assoc, ← len_pow _ _ ⟨s, le_sup_right⟩]; simp [pow_sup])

theorem gens_right [Finite ι] (M Z : K.Mod ι) : gens (M.right κ) (Z.right κ) = Nat.card κ * gens M Z :=
  tendsto_nhds_unique (tendsto_gens ..) (((tendsto_gens ..).const_mul _).congr fun s => by rw [← mul_div_assoc, ← len_right _ _ ⟨s, le_sup_right⟩]; simp [right_sup])

theorem gens_left [Finite ι] (M Z : K.Mod ι) : gens (M.left κ) (Z.left κ) = Nat.card κ * gens M Z :=
  tendsto_nhds_unique (tendsto_gens ..) (((tendsto_gens ..).const_mul _).congr fun s => by rw [← mul_div_assoc, ← len_left _ _ ⟨s, le_sup_right⟩]; simp [left_sup])

theorem gens_le_ball {M : K.Mod κ} (l : M ≤ ball D) (Z) : gens M Z ≤ gens (ball D) Z := gens_mono l le_rfl

theorem len_ker_le (f : K.Map Unit κ) (Z D) (p : 0 ≤ δ) (z : 0 ≤ θ) :
    len (ball 0 ⊓ f.submodulePreimage (ball (D + θ) ⊔ sub Z)) (ball θ) ≤ δ + θ * (gens (ball (D + δ)) (f.act (ball 0) ⊔ sub Z) + rk (f.preimage Z)) := by
  have l : f.act (twist δ (ball 0 ⊓ f.submodulePreimage (ball (D + θ) ⊔ sub Z))) ≤ twist θ (ball (D + δ)) ⊔ sub Z := by
    grw [act_twist, act_inf_preact, inf_le_right]; simp only [Hom.map_sup, twist_sub, twist_ball]; gcongr 2; linarith
  have k := gens_mono l (le_refl (twist θ (f.act (ball 0)) ⊔ sub Z)) (sup_within_iff.2 ⟨by within, LE.le.within (by order)⟩)
  grw [gens_sup_le, gens_of_le (Y := sub Z) le_sup_right, gens_anti _ (le_sup_right (a := sub Z)), gens_twist_sub, add_zero, ← act_ball] at k
  grw [← k, ← gens_le_act f _ _ Z (sup_within_iff.2 ⟨((twist_le _ p).trans inf_le_left).within, by within⟩), ← len_le_gens p z inf_le_left, sup_idem]

theorem exists_general {P : Type} (w : Weight P) [w.IsMean] {Z : P → K.Sub κ} (_ : w.IsMeanExchangeable Z) (cU : U.Countable) (cR : R.Countable) (d : Disjoint R U) (o : ∀ y, On U (Z y))
    (r : (w fun y => max (exc ⊤ (Z y) - 1) 0) < δ) : ∃ τ : K.Map Unit κ, On Rᶜ τ.graph ∧ τ.act (ball 0) ≤ ball 0 ∧ (w fun y => gens (ball 0) (τ.act (ball 0) ⊔ sub (Z y))) ≤ δ := by
  obtain ⟨M, i, rank, k⟩ := Cover.Rational.exists_le_rk_span_le_and_gens_le (w := w) (U := ball 0) (R := ⊤) (Z := Z) (ε := δ) Z cU o (by simpa using .rfl) zero_le_one (by simpa only [excess_self₃, add_zero])
  obtain ⟨S, cS, oM⟩ := ValuedField.exists_lies M
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint cU cS cR d
  replace i : move g M ≤ ball 0 := by simpa using (move g).mono i
  obtain ⟨τ, -, oτ, -, -, -, e⟩ := exists_basis Unit i.within (by simpa) cR (Lies.mono (Lies.image oM g) off.subset_compl_left)
  refine ⟨τ, oτ, e ▸ i, k.trans_eq' (congrArg _ (funext fun y => ?_))⟩
  rw [← gens_move g, e]; simp [On.fixed (o y) fix, -gens_move]

theorem Lowers.exists_module [SteinbergRankThree.Datum] [Fintype ι] {Y : Fibre n K} {X u v} {φ : K.Map ι κ} (h : Lowers Y X φ u v) (L) : ∃ M, (L ≤ ball 0 → M ≤ (lat (Y.frame (std n v))).right κ) ∧
    ∀ E, ((Y.gauss.jet _ E).right κ).act M ⊔ (sub X).left _ = (φ.left _).act (((Y.gauss.jet (std n u) E).right ι).act L) ⊔ (sub X).left _ := by
  obtain ⟨ψ, i, h⟩ := h
  have k {a b : Type} [Finite a] [Finite b] {f g : K.Map a b} {X L} (h : ∀ x, f x - g x ∈ X) : f.act L ⊔ sub X ≤ g.act L ⊔ sub X := by
    rw [← add_sub_cancel g f]
    exact sup_le ((act_add_le ..).trans (sup_le_sup_left (act_le_iff.2 (by rw [preact_sub, show (f - g).preimage X = ⊤ by ext; simp [h]]; simp)) _)) le_sup_right
  refine ⟨ψ.act L, fun l => (act_mono _ l).trans i, fun E => ?_⟩
  rw [← act_comp, ← act_comp, ← Lax.map_left]
  exact (k fun x => neg_mem_iff.1 (by rw [neg_sub]; exact h E x)).antisymm (k (h E))

end Generators

namespace Chart
variable {C : Chart n} {Z : C.Pt → C.K.Sub κ} {f : C.Pt → C.K.Map Unit κ} {φ : C.K.Map Unit κ}

variable (C) in
structure Column (U : Set Site) (D δ : ℝ) (w : Fin 2 → ℝ) (Z : C.Pt → C.K.Sub κ) (f : C.Pt → C.K.Map Unit κ) (φ : C.K.Map Unit κ) : Prop where
  reads : C.Reads Z
  on (y) : On U (Z y) ∧ On U (f y).graph
  valued : letI := C.datum; Valued C.Y f φ
  lowers : letI := C.datum; ∀ u ≥ C.weight fun _ => δ, Lowers C.Y (value C.Y Z) φ (u + C.weight w) u
  rank : 1 - δ ≤ C.mean fun y => exc ⊤ (Z y)
  lower : (C.mean fun y => gens (ball (D + δ)) ((f y).act (ball 0) ⊔ sub (Z y))) ≤ 3 * δ
  upper : (C.mean fun y => gens ((f y).act (ball 0)) (ball D ⊔ sub (Z y))) ≤ δ
  short : (C.mean fun y => dep D ((f y).act (ball 0)) (sub (Z y))) ≤ δ

theorem IsFlat.rank_pow {B c} (h : C.IsFlat N D δ w B c) : (C.mean fun y => |exc ⊤ ((B y).pow (Fin N)) - 1|) ≤ δ := by
  simpa only [← pow_top (κ := Fin N), excess_pow, Nat.card_fin] using h.rank

theorem IsFlat.exists_column {B c} (h : C.IsFlat N D δ w B c) (o : ∀ y, On U (B y) ∧ (c y).On U) (cU : U.Countable) (cR : R.Countable) (d : Disjoint R U) (sR : C.sites ⊆ R)
    (pδ : 0 < δ) (l : D ≤ D') : ∃ V f φ, V.Countable ∧ Disjoint R V ∧ C.Column V D' δ w (fun y => (B y).pow (Fin N)) f φ := by
  let := C.datum
  obtain ⟨s, ps, rfl⟩ := exists_nonneg_add_of_le l
  have off : Off C.Y.sites c := fun y => On.mono (o y).2 (d.mono_left sR).subset_compl_left
  have vf := Valued.diagonal (ι := Fin N) ⟨Fibre.integral_iff.1 h.base.choose_spec.1, off⟩
  have r := Reads.pow (ι := Fin N) h.reads
  have oB y : On U ((B y).pow (Fin N)) := by have := (o y).1; sites
  have fam := PairedFactors.Fam.of (vf.reads r) fun y => Class.HasMap.preimage (on_diag (o y).2) (oB y)
  obtain ⟨τ, oτ, iτ, gen⟩ := exists_general (δ := 2 * δ) C.mean fam.old cU cR d fam.on (((C.mean.mono fun y => by
    grw [← excess_range₂, le_top (a := Lin.Map.range _)]; exact max_le (le_abs_self _) (abs_nonneg _)).trans h.rank_pow).trans_lt (by linarith))
  have oσ : On Rᶜ (τ.comp (scalarMap s)).graph := Class.HasMap.comp oτ (on_scalarMap ..)
  have eσ : (τ.comp (scalarMap s)).act (ball 0) = twist s (τ.act (ball 0)) := by rw [act_comp, act_scalarMap, act_twist]
  generalize τ.comp (scalarMap s) = σ at oσ eσ
  have iσ := eσ.trans_le ((twist_le _ ps).trans iτ); have away := On.mono oσ (Set.compl_subset_compl.2 sR)
  obtain ⟨V, sV, cV, oσ⟩ := On.exists_countable oσ
  have e y : ((diag (Fin N) (Bop.val (c y))).comp σ).act (ball 0) = twist s ((diag _ (Bop.val (c y))).act (τ.act (ball 0))) := by rw [act_comp, eσ, act_twist]
  have pow y : (diag (Fin N) (Bop.val (c y))).act (ball 0) = (c y).lattice.pow _ := by rw [← ball_pow, act_diag_eq]; rfl
  have deep t : (ball (t + s) : C.K.Mod (Fin N)) = twist s (ball t) := by simp [add_comm]
  refine ⟨U ∪ V, _, _, cU.union cV, by sites, (PairedFactors.Fam.of r oB).reads, fun y => ⟨On.inl (oB y), Class.HasMap.comp (On.inl (on_diag (o y).2)) (On.inr oσ)⟩, vf.comp (.const iσ away),
    fun u l => r.value_eq ▸ (h.base.lowers off l).comp (.const iσ away) bot_le, ?_, ?_, le_trans ?_ h.upper, le_trans ?_ h.short⟩
  · have := (C.mean.mono (f := fun y => 1 - exc ⊤ ((B y).pow (Fin N))) fun y => (neg_sub ..).ge.trans (neg_le_abs _)).trans h.rank_pow
    rw [Weight.map_sub, mean_const] at this; linarith
  · grw [show 3 * δ = δ + 2 * δ by ring, ← gen]; nth_grw 2 [← h.lower]; rw [← Weight.const_mul, ← Weight.map_add]
    refine C.mean.mono_ae (vf.1.mono fun y i => ?_)
    grw [e, add_right_comm, deep, gens_twist_sub, gens_trans _ ((diag _ (Bop.val (c y))).act (ball 0)) _ _ (sup_within_iff.2 ⟨by within, i.within⟩),
      Cover.Rational.gens_act_eq, Cover.Rational.preact_sup_act, preact_sub, pow, ← ball_pow (D + δ), Lax.map_pow, ← pow_sup, gens_pow, Nat.card_fin]
  all_goals rw [← Weight.const_mul]; refine C.mean.mono_ae (vf.1.mono fun y i => ?_); have le := act_mono (diag _ (Bop.val (c y))) iτ
  · grw [e, deep, gens_twist_sub, gens_mono le le_rfl (torsion i le_sup_right), pow, ← ball_pow D, Lax.map_pow, ← pow_sup, gens_pow, Nat.card_fin]
  have j : (c y).lattice ≤ ball 0 ∨ N = 0 := (eq_or_ne N 0).symm.imp_left fun z x m =>
    mem_pow.1 ((ball_pow 0).ge (i ((pow y).ge (mem_pow.2 fun _ => m : (fun _ => x ()) ∈ _)))) ⟨0, by omega⟩
  grw [e, dep_eq ((twist_le _ ps).trans (le.trans i)), deep, ← twist_sub s, ← Hom.map_sup, len_twist _ _ _ (torsion (le.trans i) le_sup_left), len_mono_left le _ (torsion i le_sup_left), pow, ← ball_pow D,
    Lax.map_pow, ← pow_sup, len_pow _ _ ((Bop.lattice_within_ball ..).trans_le le_sup_left)]
  obtain j | j := j <;> simp [dep_eq, j]

namespace Column
variable (h : C.Column U D δ w Z f φ) (pδ : 0 < δ)
include h

theorem inj : (C.mean fun y => rk ((f y).preimage (Z y))) ≤ 4 * δ := by
  grw [C.mean.mono fun y => rk_preimage_le (f y) (Z y) (D + δ), Weight.map_add, Weight.map_sub, mean_const, h.lower, ← h.rank]; simp; linarith

include pδ

theorem basis {τ q} (i : τ.act (ball 0) ≤ ball (D + δ)) (gen : (C.mean fun y => gens (ball (D + δ + δ)) (τ.act (ball 0) ⊔ sub (Z y))) ≤ 2 * δ) (l : 12 * δ ≤ γ)
    (iq : ∀ y, Bop.lattice (q y) ≤ ball 0) (k : ∀ y, exc (τ - (f y).comp (Bop.val (q y))).range (Z y) ≤ gens (τ.act (ball 0)) ((f y).act (ball 0) ⊔ sub (Z y))) :
    C.Basis (D + δ) γ w Z τ q := by
  let := C.datum
  replace k := (C.mean.mono fun y => (k y).trans (gens_le_ball i _)).trans h.lower
  refine ⟨h.reads, iq, fun θ θ₁ => ?_, by linarith [h.rank], ((C.mean.mono fun y => gens_le_ball (by gcongr; linarith) _).trans gen).trans (by linarith), f, φ, h.valued,
    fun u m => h.lowers u ((C.weight_mono fun _ => by linarith).trans m), by linarith⟩
  rw [size_eq]
  refine le_trans ?_ (C.mean.mono_ae (h.valued.1.mono fun y j => (le_len_mult (δ := δ + δ) τ (f y) (Z y) D (iq y) j (by positivity) (zero_le_one.trans θ₁)).trans
    (clip_eq_len (le_pole (iq y)) le_rfl).ge))
  grw [Weight.map_sub, mean_const, Weight.const_mul, Weight.map_add, Weight.map_add, Weight.map_add, h.upper, k, h.inj, ← add_rotate D, gen]; nlinarith

theorem window (cU : U.Countable) (d : Disjoint C.sites U) (θ₁ : 1 ≤ θ) (pD : 0 ≤ D) (l : 8 * δ ≤ γ) : C.Window D θ γ γ w Z := by
  let := C.datum
  have pθ := one_pos.trans_le θ₁; have pγ : δ ≤ γ := by linarith
  have iφ := (h.valued.1.exists.elim fun _ _ => ((Sees.ball (θ := 1)).sees_preact h.valued).len_eq one_pos 0).1
  replace iφ : φ.act (ball 0) ≤ ball 0 := by simpa [← act_twist] using (twist (-1)).mono (act_le_iff.2 iφ)
  obtain ⟨M, le, eq⟩ := (h.lowers (C.weight fun _ => γ) (C.weight_mono fun _ => pγ)).exists_module ((lat (C.Y.frame _)).right Unit)
  replace le := le (by grw [lat_le_ball, ball_right])
  have jet u E : (C.Y.gauss.jet (std n u) E).act (lat (C.Y.frame _)) ≤ ball 0 := by grw [← C.Y.gauss_lattice, C.Y.gauss.jet_le, lat_le_ball]; simp
  refine ⟨U, _, _, M, cU, d, ((Weighs.ball 0).act h.valued.reads_graph).sup (Reads.weighs h.reads), fun y => by have ⟨_, _⟩ := h.on y; sites, le,
    fun E => le_sup_left.trans ((eq E).trans_le (by grw [act_right, jet, ball_right, ← ball_left, act_left, left_sup])), ?_, fun v m => ?_⟩
  · exact ((C.mean.mono_ae (h.valued.1.mono fun y i => PairedFactors.dep_le_of_le (sup_le_sup_left le_sup_right _) i)).trans h.short).trans (by nlinarith)
  replace m : C.weight (fun _ => γ) + C.weight w ≤ C.weight v := by rw [add_comm, ← C.weight.map_add]; exact C.weight_mono m
  change θ * (C.vol w - γ * rk (C.Y.frame (std n (C.weight v)))) ≤ dep _ (((C.Y.gauss.jet (std n (C.weight fun _ => γ)) (std n (C.weight v))).right κ).act M)
    ((sub (value C.Y Z)).left _)
  have wide := C.vol_mono (le_add_of_nonneg_left fun _ => pδ.le.trans pγ : w ≤ _)
  rw [C.vol_eq (_ + w), C.weight.map_add] at wide
  rw [dep_eq (by grw [le, act_right, jet, ball_right]), ← len_sup_of_le le_sup_right, eq, len_sup_of_le le_sup_right, act_right, jet_lat _ m, ← ball_left, ← left_sup,
    len_image _ _ _ (within_left (by grw [lat_le_ball, ball_right, ← ball_left, act_left, iφ, ball_left]) le_sup_left), preact_left]
  have k := (Sees.ball.sees_preact (Valued.const (φ := scalarMap D) (by simpa using ball_le_ball pD) (on_scalarMap ..))).len_le ((Reads.sees h.reads (D + θ)).sees_preact h.valued) (by positivity)
    (right_mono (lat_mono (germs_le C.Y (u := C.weight (fun _ => γ) + C.weight w) (E := C.weight v))))
  rw [show (scalarMap D : C.K.Map Unit Unit).submodulePreimage (ball (D + θ)) = ball θ from
    eq_of_forall_le_iff fun _ => by rw [← act_le_iff, act_scalarMap, ← twist_ball, twist_le_twist_iff], ball_left, ← ball_right, len_right _ _ (by within), len_lat_ball _ pθ.le, rk_germs _ m] at k
  have small : (C.mean fun y => len (ball 0 ⊓ (f y).submodulePreimage (ball (D + θ) ⊔ sub (Z y))) (ball θ ⊔ ball (D + θ))) ≤ θ * γ := by
    grw [sup_eq_left.2 (ball_le_ball (by linarith) : ball (D + θ) ≤ (ball θ : C.K.Mod Unit)), C.mean.mono (fun y => len_ker_le (f y) (Z y) D pδ.le pθ.le) (bdd_len θ),
      Weight.map_add, mean_const, Weight.const_mul, Weight.map_add, h.lower, h.inj]
    nlinarith
  have := rk_nonneg (C.Y.frame (std n (C.weight v)))
  simp only [Nat.card_unique, Nat.cast_one] at k
  linear_combination k + rk (C.Y.frame (std n (C.weight v))) * small + θ * wide

end Chart.Column

variable {C : ι → Chart n} {Q : Common C}

omit [n.AtLeastTwo] in
theorem Common.Mem.exists_column {A : Family C κ} (h : Q.Mem A) (cU : U.Countable) (cR : R.Countable) (d : Disjoint R U) (o : ∀ p y, On U (A p y)) (pδ : 0 < δ)
    (r : ∀ p, ((C p).mean fun y => |exc ⊤ (A p y) - 1|) ≤ δ) (D) : ∃ (V : _) (τ : Q.F.Map Unit κ), V.Countable ∧ Disjoint R V ∧ Q.k τ.graph ∧ On V τ.graph ∧ τ.act (ball 0) ≤ ball D ∧
      ∀ p, ((C p).mean fun y => gens (ball (D + δ)) (((Q.emb p).onMap τ).act (ball 0) ⊔ sub (A p y))) ≤ 2 * δ := by
  obtain ⟨X, ⟨kX, rX⟩, k⟩ := h.near.exists_transverse (half_pos pδ) pδ zero_le_one
  obtain ⟨S, cS, oX⟩ := GaussianFoundations.exists_on X
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint cU cS cR d
  replace oX := On.mono (On.image oX g) off.subset_compl_left
  have s := (Q.ground.lat (Q.k.perm_mem g kX)).act (f := scalarMap D) (by rw [graph_scalarMap]; exact Class.inter _ fun _ => Class.comap _ (Q.ground.scalar D))
  rw [act_scalarMap] at s
  obtain ⟨τ, -, kτ, -, oτ, -, -, -, i⟩ := s.exists_basis Q.ground Unit (by simp [rX]) cR
  obtain ⟨V, sV, cV, oτ⟩ := On.exists_countable oτ
  refine ⟨V, τ, cV, by sites, kτ, oτ, by grw [i, lat_le_ball]; simp, fun p => le_of_mul_le_mul_left (le_trans ?_ ((k p).trans ?_)) pδ⟩
  swap; · have := r p; simp only [excess_of_ge₂ le_top, rk_top, sub_right_comm _ _ (1 : ℝ), abs_sub_comm _ (rk _)] at this; grw [this]; linarith
  rw [show ((Q.emb p).onMap τ).act (ball 0) = twist D (lat (GaussianFoundations.perm g (Q.emb p X))) by simpa [mod_act] using congr(Q.mod p $i), ← Weight.const_mul]
  refine (C p).mean.mono (fun y => ?_) (by fun_prop) (bdd_len δ)
  have e := gens_move g (ball δ) (lat (Q.emb p X) ⊔ sub (A p y))
  rw [Hom.map_sup, move_sub, move_ball, move_lat, On.fixed (o p y) fix] at e
  rw [← twist_ball, gens_twist_sub, e, sup_right_comm]; simpa using le_len_sup_twist (ball 0) (lat (Q.emb p X) ⊔ sub (A p y)) pδ.le

structure Twigs.Based (X : Twigs Q) (U : Set Site) (D δ : ℝ) (w : Fin 2 → ℝ) (B : Family C (Fin N)) (τ : Q.F.Map Unit (Fin N)) (q : Tuple C) : Prop where
  countable : U.Countable
  off : Disjoint (allSites C) U
  line : X.Line w δ B
  rational : Q.k τ.graph
  pos : 0 ≤ D
  le : τ.act (ball 0) ≤ ball D
  on_τ : On U τ.graph
  on (p y) : On U (B p y) ∧ (q p y).On U
  basis (p) : ∀ γ ≥ δ, (C p).Basis D γ w (B p) ((Q.emb p).onMap τ) (q p)
  window : ∀ θ ≥ 1, ∀ D' ≥ D, ∀ p, (C p).Window D' θ δ δ w (B p) ∧ ((C p).mean fun y => max (exc ⊤ (B p y) - 1) 0) ≤ δ

theorem Twigs.Flats.exists_based [Finite ι] [Nonempty ι] {X : Twigs Q} (h : X.Flats) (pw : ∀ k, 0 < w k) (pγ : 0 < γ) (cR : R.Countable) (sR : allSites C ⊆ R) :
    ∃ (N U D : _) (B : Family C (Fin (N + 1))) (τ q : _), Disjoint R U ∧ X.Based U D γ w B τ q := by
  obtain ⟨δ, pδ, δ₁, l⟩ := exists_small ((near_zero (f := id) (g := fun _ => 1 / 2) (by simp)).and (near_zero (f := (12 * ·)) (g := fun _ => γ) (by simpa)))
  obtain ⟨N, U, B, cU, dU, line, h⟩ := h w pw δ pδ R cR
  choose d c o flat using h
  obtain _ | N := N
  · have := (flat (Classical.arbitrary ι)).rank; simp at this δ₁; linarith
  obtain ⟨D, pD, deep⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun p => eventually_ge_atTop (d p))).exists
  have col p {D'} (l : D ≤ D') := (flat p).exists_column (o p) cU cR dU ((subset_allSites p).trans sR) pδ ((deep p).trans l)
  choose V f φ cV dV h using (col · le_rfl)
  have oB p y : On U ((B p y).pow (Fin (N + 1))) := by have := (o p y).1; sites
  obtain ⟨W, τ, cW, dW, kτ, oτ, iτ, gen⟩ := (X.mem (X.line line)).exists_column cU cR dU oB pδ (flat · |>.rank_pow) (D + δ)
  obtain ⟨L, dL, cL, solve⟩ := exists_solve_on (a := Unit) (b := Unit) (c := Fin (N + 1)) (cW.union (Set.countable_iUnion cV)) cR (dW.union_right (Set.disjoint_iUnion_right.2 dV))
  choose m om im k using fun p y => solve _ _ _ (on_onMap (Q.emb p) (On.inl oτ)) (On.inr (On.mono ((h p).on y).2 (Set.subset_iUnion V p))) (On.inr (On.mono ((h p).on y).1 (Set.subset_iUnion V p)))
  choose q e using fun p y => exists_bop_val_eq_of_act_ball_le (im p y)
  simp only [← e] at om im k
  have off := (dU.union_right dW).union_right dL
  refine ⟨N, _, D + δ, _, τ, q, off, (cU.union cW).union cL, off.mono_left sR, X.line_mono line (by linarith), kτ, by positivity, iτ, On.inl (On.inr oτ),
    fun p y => ⟨On.inl (On.inl (oB p y)), On.inr (om p y)⟩, fun p _ z => (h p).basis pδ (by simpa [mod_act] using (Q.mod p).mono iτ) (gen p) (l.trans z) (im p) (k p),
    fun θ θ₁ D' z p => ⟨?_, ((C p).mean.mono fun y => max_le (le_abs_self _) (abs_nonneg _)).trans ((flat p).rank_pow.trans (by linarith))⟩⟩
  obtain ⟨V, f, φ, cV, dV, h⟩ := col p (D' := D') (by linarith)
  exact h.window pδ cV (dV.mono_left ((subset_allSites p).trans sR)) θ₁ (by linarith) (by linarith)

end SteinbergForms.Canonical
