import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.Lines
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.Hall

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
open HodgeMetricFramesVote (ev)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {σ : Scales} {𝒦 : Kernels X σ} {S U V : Set Site} {O : Set X.G}
  {w : Width} {e η t v d D : ℝ} {ι α : Type} [Fintype ι] [Fintype α] {f g : Y.Pt → Bop K} {p : X.Pack (fun _ => t) (σ.div fun _ => t)} (A : Action 𝒦 p S)

set_option linter.unusedSectionVars false

theorem excess_range_col_perm (g : Equiv.Perm Site) (P : ι → Y.Pt → Bop K) (Z : K.Sub Unit) (y) :
    exc (ev (col (g • P ·)) y).range ((perm g Z).pow ι) = exc (ev (col P) y).range (Z.pow ι) := by
  rw [← (perm g).excess_hom_eq (X := (ev (col P) y).range), show col (g • P ·) = (col P).map (g • ·) from rfl, Cover.Lengths.ev_smul]; simp [-Emb.excess_hom_eq]

theorem Action.θ_congr (m : f ∈ standardPoleForms Y S) (k : g ∈ standardPoleForms Y S) (e : f =ᶠ[Y.large] g) : A.θ f = A.θ g := by
  rw [A.θ_eq m, A.θ_eq k]
  exact Action.mk_congr ((inner_wide ((eventually_acts m A.le fun _ => t).and (eventually_acts k A.le fun _ => t))).mono fun i h y => by rw [Y.gauss.act_congr h.1 h.2 e])

theorem Action.commute {x : Y.Pt → K.Map Unit Unit} (m : f ∈ standardPoleForms Y S) (o : Off U f) (far : Disjoint S U) (on : ∀ y, On U (x y).graph) : Commute (still X x) (A.θ f) :=
  Map.Germs.IsGermOnSites.commute ⟨_, rfl, fun _ => on⟩ (A.on_θ m o) (by grind)

namespace Model

variable (M : Model X σ S O w v e d D)

noncomputable def read (φ : (Y.Pt → Bop K) → Germ Y (inner X)) (z : Fin M.N → Y.Pt → Bop K) : Germ Y (inner X) := ∑ i, still X (M.ρ i) * φ (z i)

theorem off (o : ∀ y, (f y).On M.U) : Off S f := fun y => (o y).mono M.far.subset_compl_left

theorem P_mem (i) : M.P i ∈ standardPoleForms Y S := Base.mem (M.base i) (M.off (M.solid.on i))

theorem F_mem : M.F ∈ standardPoleForms Y S := mem_standardForms_of_off (w := weight σ w + fun _ => e) (by simpa [smul_std, div_eq] using M.integral.1) (M.off (M.on · |>.1))

theorem c_mem : M.c ∈ standardPoleForms Y S := mem_standardForms_of_off (smul_std (n := n) e ▸ M.flat.1.1) (M.off (M.on · |>.2))

theorem read_inside {τ : Fin M.N → Bop K} (o : ∀ i, (τ i).On Sᶜ) (m : f ∈ standardPoleForms Y S) (k : g ∈ standardPoleForms Y S) (h : ∀ i, Inside M.B ((fun _ => τ i) * f - M.P i * g)) :
    M.read (plain X) (fun i _ => τ i) * A.θ f = M.read A.θ M.P * A.θ g := by
  simp only [read, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  let z : standardPoleForms Y S := ⟨_, const_mem (o i)⟩ * ⟨f, m⟩ - ⟨_, M.P_mem i⟩ * ⟨g, k⟩
  have : still X (M.ρ i) * A.hom z = 0 := A.θ_inside M.solid.fam M.expr M.solid.countable M.far (M.kills i) z.2 (h i)
  simp only [z, map_sub, map_mul, mul_sub, sub_eq_zero, ← mul_assoc] at this
  exact .trans (congrArg (still X _ * · * _) (A.θ_const (o i)).symm) this

theorem first : rank (M.read (plain X) M.P * plain X M.F - plain X M.c) ≤ e := by
  rw [read, ← sum_inside M.kills M.inside, ← sub_one_mul]; exact (rank_mul ..).1.trans M.inverse

theorem second : rank (M.read A.θ M.P * A.θ M.F - A.θ M.c) ≤ e := by
  rw [← M.read_inside A (fun i => (M.on_ρ i).1.mono M.far.subset_compl_left) M.c_mem M.F_mem M.inside, ← sub_one_mul]; exact (rank_mul ..).1.trans M.inverse

theorem commute (m : f ∈ standardPoleForms Y S) (o : Off M.U f) : Commute (M.read A.θ M.P) (A.θ f) := .sum_left _ _ _ fun i _ =>
  (A.commute m o M.far (M.on_ρ i).2).mul_left (show _ * _ = _ by rw [← A.θ_mul (M.P_mem i) m, ← A.θ_mul m (M.P_mem i), o.commute (M.solid.on i)])

theorem bound (l : v ≤ t) (pw : 0 ≤ w) {x} (h : A.Holds ((fun _ => t) + w) x) : tl D (M.read A.θ M.P * x) ≤ 0 := by
  rw [read, Finset.sum_mul]
  refine germTail_sum_nonpos fun i _ => ?_
  refine ((congrArg (tl · _) (add_zero D)).symm.trans (germTail_power_mul ..).symm).trans_le ?_
  rw [← mul_assoc, ← mul_assoc, show power D * still X (M.ρ i) = Cores.mk _ fun _ y => scalarMap D * M.ρ i y from (map_mul (Cores.mk _) (fun _ _ => _) fun _ => M.ρ i).symm]
  exact A.tl_base (ρ := fun y => scalarMap D * M.ρ i y) M.solid.fam M.expr M.solid.countable M.far (M.base i) (M.P_mem i) ((weight σ).monotone (a := fun _ => v) (b := fun _ => t) fun _ => l) pw
    (fun y z m => by simp [show M.ρ i y z = 0 by simpa using M.kills i y m]) (fun y => by grw [act_mul, M.bounded]; simp) h

end Model

variable (X 𝒦) in
set_option maxHeartbeats 600000 in
theorem eventually_cut (pw : w.Pos) (z : 0 < η) : ∀ᶠ e in 𝓝 0, ∀ {S O v d D} {p : X.Pack (fun _ => e) (σ.div fun _ => e)} (A : Action 𝒦 p S) (M : Model X σ S O w v e d D) {i}
    {τ : Fin (A.N i) → Bop K}, S.Countable → v ≤ e → Bop.toMap (col τ) = A.ι i → X.V.Fits p.R i.2 →
      (1 - 8 * e ≤ Y.gauss.mean fun y => exc (ev (col fun l : _ × _ => M.P l.1 * fun _ => τ l.2) y).range ((M.B y ⊔ p.Z i.2 y).pow _)) →
        IsApproximateBasis (fun y => M.line.kernel y ⊔ p.Z i.2 y) (fun y => M.B y ⊔ p.Z i.2 y) (fun l : _ × _ => M.P l.1 * fun _ => τ l.2) (weight σ w) η := by
  filter_upwards [eventually_solid Y σ w z] with e solid S O v d D p A M i τ c l eq fits big
  obtain ⟨g, fix, far⟩ := exists_copy M.solid.countable c (Y.countable.union M.solid.countable) M.far.symm
  let r := Scales.reader p w
  have sub := Set.image_mono (f := g) A.subset
  have off := (Set.disjoint_union_left.1 far).1
  have fam := (r.fam_Z fits (off.mono_right sub)).mono sub
  have on (k) : (g • τ k).On (g '' S) := by simpa [Bop.On, Bop.val_perm] using On.image (on_col (eq ▸ (A.on i).1) k) g
  have moved (l : _ × _) : g • (M.P l.1 * fun _ => τ l.2) = M.P l.1 * fun _ => g • τ l.2 := by rw [smul_mul', smul_eq_self (M.solid.on _) fix]; rfl
  simp only [← excess_range_col_perm g (fun l : _ × _ => M.P l.1 * fun _ => τ l.2)] at big
  refine ⟨g, M.U ∪ g '' S, ?_⟩
  simp only [Hom.map_sup, moved, fun y => On.fixed (M.solid.fam.on y) fix, fun y => On.fixed (M.solid.small.on y) fix] at big ⊢
  refine solid (M.solid.countable.union (c.image g)) (M.solid.far.union_right off) (M.solid.small.inl.sup fam.inr) (M.solid.fam.inl.sup fam.inr)
    (fun y => sup_le_sup_right (M.solid.le y) _) (fun l y => .mul (On.inl (M.solid.on ..)) (On.inr (on _)))
    (fun k => Base.change (M.base _) ((weight σ).monotone fun _ => l) M.solid.fam (M.solid.fam.inl.sup fam.inr) (fun _ => le_sup_left) (M.solid.off _)
      (by simpa [Bop.lattice_perm] using (move g).mono (lattice_col (eq ▸ A.integral i) k.2)) ((on _).mono off.subset_compl_left)) big fun u pu wide => ?_
  have thin (k) : X.V.bound * i.2.peak k ≤ e := by simpa [p.width_eq] using fits.wide k
  have := pad_count (u := u + w + fun _ => 3 * e) 𝒦.packs M.line (M.solid.far.mono_right M.subset) r fits (far.mono (Set.union_subset_union_right _ M.subset) sub) pu
    (fun k => (add_pos (pw k) M.small.1).le) (fun l k => by linarith [wide k, thin l, M.small.2]) fun k => by
      rw [show r.R.width = _ from p.width_eq]; simp; linarith [thin k, M.small.2]
  rw [show r.pad g i.2 M.line.kernel = fun y => M.line.kernel y ⊔ perm g (r.Z i.2 y) by ext1; simp [Reader.pad]] at this
  refine (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc, Nat.card_prod, Nat.cast_mul, mul_mul_mul_comm, Nat.card_fin, Nat.card_fin]
  have := M.small.1
  refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) (A.size i)).trans ?_) (rk_nonneg _)
  grw [mul_div_left_comm, div_self_le_one, mul_one, M.small.2]

namespace Model

variable (M : Model X σ S O w v e d D)

theorem full : 1 - 2 * e ≤ rank (M.read (plain X) M.P) := by
  have a := rank_add (M.read (plain X) M.P * plain X M.F) (-(M.read (plain X) M.P * plain X M.F - plain X M.c))
  have b : 1 - e ≤ rank (plain X M.c) := (M.flat.narrow (M.small.1.trans_le M.small.2)).2.trans (rank_still _).ge
  rw [rank_neg, neg_sub, add_sub_cancel] at a
  linarith [M.first, (rank_mul (M.read (plain X) M.P) (plain X M.F)).1]

noncomputable def row (i) (l : Fin M.N × Fin (A.N i)) (y : Y.Pt) : K.Map Unit Unit := M.ρ l.1 y * entry (A.row i y) l.2

theorem kills_row : ∀ᶠ i : ℝ × Cell X.G in inner X, ∀ l y, M.B y ⊔ p.Z i.2 y ≤ (M.row A i l y).ker := (A.kills_row.and A.on_row).mono fun i h l y => by
  refine le_trans ?_ (Lin.Map.preimage_comp ..).ge
  grw [← image_le_iff, Lin.Map.image_sup, image_le_iff.2 (kills_entry (h.1 y) _), sup_bot_eq]
  exact le_trans (by simpa using image_pow_le (on_entry (h.2 y) l.2) (On.mono (M.solid.fam.on y) M.far.subset_compl_left)) (M.kills ..)

theorem row_basis {τ : ∀ i, Fin (A.N i) → Bop K} (eq : ∀ i, Bop.toMap (col (τ i)) = A.ι i) :
    (Cores.mk (inner X) fun i y => ∑ l, M.row A i l y * Bop.val (M.P l.1 y * τ i l.2)) = M.read (plain X) M.P := by
  rw [← mul_one (M.read ..), ← A.inverse, read, sum_still]
  refine .trans (Action.mk_congr (A.on_row.mono fun i o y => ?_)) (map_mul ..)
  change _ = (∑ l, M.ρ l y * Bop.val (M.P l y)) * (A.row i y).comp (A.ι i)
  rw [← eq, ← sum_entry, Finset.sum_mul_sum, Fintype.sum_prod_type]
  congr! 2 with k _ l
  rw [row, map_mul]; exact (Map.commute_of_on (on_entry (o y) l) (M.solid.on k y) M.far).mul_mul_mul_comm ..

theorem exists_section (l : v ≤ t) (m : f ∈ Y.forms (σ.div w)) (o : Off S f) :
    ∃ s : ∀ i, _ → Bop K, (Cores.mk (inner X) fun i y => ∑ l, M.row A i l y * Bop.val (s i l)) = M.read A.θ M.P * A.θ f := by
  have act : Y.Acts (σ.div fun _ => t) (σ.div ((fun _ => t) + w)) f := acts m (o.mono A.le) (weight_add (σ := σ) (fun _ => t) w).ge
  choose φ int eq using fun k => A.exists_lower M.solid.fam M.expr M.solid.countable M.far (M.base k) (M.P_mem k) ((weight σ).monotone fun _ => l)
  obtain ⟨y⟩ := Y.gauss.mean.nonempty
  have within (k i) : ((φ k i).comp (A.base.map (Y.act _ _ f) i y)).act (ball 0) ≲ ball 0 := by
    obtain ⟨τ, deep⟩ := (Y.gauss.eventually_integral act.mem).exists
    have : (Y.act _ _ (Filling.pw τ * f)).act (ball 0) ≤ ball 0 := Generate.Takes.ball ⟨deep, .mul .pw act.2⟩
    have e : A.base.map (Y.act _ (σ.div ((fun _ => t) + w)) (Filling.pw τ * f)) i y = (scalarMap τ).comp (A.base.map (Y.act _ _ f) i y) := by
      rw [act.act_power_mul, ← FilledFibreForms.diag_scalarMap, ← FilledFibreForms.diag_scalarMap (ι := _ × _)]; ext; simp [Reduction.ValuationRanks.Valuations.diag_apply]
    refine ⟨τ, ?_⟩
    replace e := congr(($e).act (ball 0)).trans (act_comp ..)
    grw [act_comp, ← act_twist, ← act_scalarMap, ← e, act_comp, A.base_le, right_le_ball this, int]
  choose s hs using fun k i => FilledFibreForms.exists_toMap (within k i)
  refine ⟨fun i l => s l.1 i l.2 (), ?_⟩
  have each (k) : still X (M.ρ k) * A.θ (M.P k) * A.θ f = Cores.mk _ fun i y => ∑ l, M.row A i (k, l) y * Bop.val (s k i l ()) := by
    rw [mul_assoc, ← A.θ_mul (M.P_mem k) (mem_standardForms_of_off m o), Action.θ, A.ev_mul (M.P_mem k) act]
    refine (eq k _ (M.kills k) _).trans ((map_mul ..).symm.trans (congrArg _ (funext₂ fun i y => ?_)))
    simp only [row, mul_assoc, ← Finset.mul_sum, sum_entry]
    exact congrArg (M.ρ k y * (A.row i y).comp ·) (hs k i).symm
  simp only [read, Finset.sum_mul, each, ← map_sum, Fintype.sum_prod_type]
  congr 1; ext1; ext1; simp

theorem corank {i : ℝ × Cell X.G} (fits : X.V.Fits p.R i.2) (y) : Nat.card (Fin M.N × Fin (A.N i)) * exc ⊤ (M.B y ⊔ p.Z i.2 y) ≤ 1 + e := by
  let r := Scales.reader p w
  have := HodgeMetricFramesVote.excess_mul_pow (X := ⊤) (A := ⊤) (Class.top _) (On.mono (M.solid.fam.on y) M.far.subset_compl_left) (Class.top _) (On.mono (r.on_Z i.2 y) A.subset)
  simp only [pow_unit, inf_top_eq, top_inf_eq, r.excess_top_Z_eq_unit_mul_area fits] at this
  grw [show exc ⊤ (M.B y ⊔ p.Z i.2 y) ≤ _ from this, Nat.card_prod, Nat.cast_mul, mul_mul_mul_comm, Nat.card_fin, Nat.card_fin]
  have := M.small.1; have := exc_nonneg ⊤ (M.B y)
  refine (mul_le_of_le_one_right (by positivity) (A.size i)).trans ?_
  grw [M.line.corank, mul_div_left_comm, div_self_le_one, mul_one, M.small.2]

end Model

theorem Inside.moved {B} {g : Equiv.Perm Site} (h : Inside B f) (b : Fam Y U B) (fix : ∀ s ∈ U, g s = s) : Inside B (g • f) := by
  simpa only [fun y => On.fixed (b.on y) fix] using h.perm g

variable (X σ α) in
theorem eventually_sum (pw : w.Pos) (z : 0 < η) : ∃ m : ℕ, ∀ᶠ e in 𝓝 0, ∀ {S O v d D} (M : Model X σ S O w v e d D) (g : α → standardPoleForms Y S), S.Countable →
    (∀ a, (g a).1 ∈ Y.forms (σ.div w)) → ∃ (c : standardPoleForms Y S) (x : α → Fin m → standardPoleForms Y S) (τ : Fin m → Fin M.N → Bop K), Y.Narrow η c.1 ∧ (∀ a l, (x a l).1 ∈ Y.forms (η • std n 1)) ∧
      (∀ l i, (τ l i).On Sᶜ) ∧ ∀ a, M.read (plain X) M.P * plain X (g a) * plain X c = ∑ l, M.read (plain X) (fun i _ => τ l i) * plain X (x a l) := by
  obtain ⟨m, gen⟩ := eventually_generate Y α (w := weight σ w) (fun k => (mul_pos (σ.pos k) (pw _)).le) z
  refine ⟨m, gen.mono fun e gen S O v d D M g cS mg => ?_⟩
  obtain ⟨τ, c, x, narrow, mx, ins⟩ := gen (g := (g · |>.1)) M.solid fun a => ⟨mg a, Off.mono (g a).2.1 M.root⟩
  obtain ⟨V, cV, dV, oV⟩ := exists_sites (a := (g · |>.1)) (fun a => ⟨_, mg a⟩) (g · |>.2.1)
  obtain ⟨k, fix, o⟩ := Y.exists_fixing (a := fun j : Option (_ × _ ⊕ _ × _) => j.elim c (Sum.elim x.uncurry fun j _ => τ j.1 j.2))
    (Option.rec ⟨_, narrow.1⟩ (Sum.rec (fun j => ⟨_, mx j.1 j.2⟩) fun _ => ⟨0, Y.const_mem _⟩)) (M.solid.countable.union cV) cS (M.far.union_right dV).symm
  refine ⟨⟨k • c, mem_standardForms_of_off (smul_std (n := n) η ▸ Y.perm_mem k narrow.1) (o none)⟩, fun a l => ⟨k • x a l, mem_standardForms_of_off (smul_std (n := n) η ▸ Y.perm_mem k (mx a l)) (o (some (.inl (a, l))))⟩,
    fun l i => k • τ i l, ⟨Y.perm_mem k narrow.1, by simpa only [Y.gauss.rank_perm] using narrow.2⟩, fun _ _ => Y.perm_mem k (mx ..),
    fun l i => o (some (.inr (i, l))) Y.gauss.mean.nonempty.some, fun a => ?_⟩
  simp only [Model.read, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := ((ins a i).moved M.solid.fam.inl fix).still_mul (X := X) (M.kills i)
  simpa only [smul_sub, smul_mul', Finset.smul_sum, smul_eq_self (fun y => On.inl (M.solid.on i y)) fix, smul_eq_self (fun y => On.inr (oV a y)) fix, map_sub, map_mul, map_sum,
    mul_sub, sub_eq_zero, Finset.mul_sum, mul_assoc] using! this

variable (X 𝒦) in
theorem eventually_fraction (w) (z : 0 < η) : ∀ᶠ e in 𝓝 0, ∀ {S O t v d D} {p : X.Pack (fun _ => t) (σ.div fun _ => t)} (A : Action 𝒦 p S) (M : Model X σ S O w v e d D)
    (τ : Fin M.N → Bop K), S.Countable → (∀ i, (τ i).On Sᶜ) → ∃ c F : standardPoleForms Y S, Map.Flat Y 1 η c.1 ∧ F.1 ∈ Y.forms (σ.div w + η • std n 1) ∧
      M.read (plain X) (fun i _ => τ i) * A.θ c = M.read A.θ M.P * A.θ F := by
  obtain ⟨δ, ⟨q, -⟩, flat⟩ := Map.exists_flat (n := n) z
  filter_upwards [eventually_divide Y (weight σ w) q] with e divide S O t v d D p A M τ cS off
  obtain ⟨c, narrow, F, mF, ins⟩ := divide M.solid.isApproximateBasis_of_solid τ
  obtain ⟨r, mr, flat⟩ := flat narrow
  replace mF : F * r ∈ Y.forms (σ.div w + η • std n 1) := Y.mul_mem' mF mr (by rw [div_eq]; module)
  obtain ⟨V, cV, dV, oV⟩ := exists_sites (Y := Y) (a := fun i _ => τ i) (fun _ => ⟨0, Y.const_mem _⟩) fun i _ => off i
  obtain ⟨k, fix, o⟩ := Y.exists_fixing (a := (cond · (c * r) (F * r))) (Bool.rec ⟨_, mF⟩ ⟨_, flat.1.1⟩) (M.solid.countable.union cV) cS (M.far.union_right dV).symm
  have a := mem_standardForms_of_off (smul_std (n := n) η ▸ Y.perm_mem k flat.1.1) (o true)
  have b := mem_standardForms_of_off (w := weight σ w + fun _ => η) (by simpa only [smul_std, map_add] using! Y.perm_mem k mF) (o false)
  refine ⟨⟨_, a⟩, ⟨_, b⟩, ⟨flat.1.perm k, by simpa only [Y.gauss.depth_perm] using! flat.2⟩, Y.perm_mem k mF, M.read_inside A off a b fun i => ?_⟩
  simpa only [sub_mul, mul_assoc, smul_sub, smul_mul', smul_eq_self (fun y => On.inl (M.solid.on i y)) fix, smul_eq_self (fun y => On.inr (oV i y)) fix, cond]
    using ((ins i).mul r).moved M.solid.fam.inl fix

end SteinbergForms.Canonical.Folding.Cores
