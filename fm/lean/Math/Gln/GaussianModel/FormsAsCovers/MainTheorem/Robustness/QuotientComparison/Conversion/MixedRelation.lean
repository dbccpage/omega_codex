import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.SubspaceFamilyTransfer

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix Values
open Summit.Near (EvenSiteBaseChange)
open Weak (ample spread_mem)

variable {P K α β : Type} [Divisors P] [OpField K] [Fintype α] [Fintype β] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c p t : Deg H} {θ θ' : ℝ}

theorem norm_fn_spread {Z : X.Over} (c : Summit.Change Y.K Y.F Z.K Z.F) (σ) : ‖Z.fn (Weak.spread c σ)‖ = ‖Y.fn σ‖ := by simpa using norm_spread c 0 0 σ

def LiesOn (S : Set Site) (V : Submodule Kᵐᵒᵖ (α → K)) : Prop := ∃ Q : Matrix α α K, (∀ i j, Lies S (Q i j)) ∧ Mx.img Q = Rk.closure V

theorem exists_off {C : Type} [OpField C] [Consts C K] [Serves C K] {U : Submodule Kᵐᵒᵖ (α → K)} (s : Saturated U) (γ : 𝔖) (k : ∀ c, ∀ v ∈ U, (γ⁻¹ • ev (emb C K c)) • v ∈ U) :
    ∃ Q : Matrix α α K, Mx.img (Q.map (γ⁻¹ • od ·)) = U := by
  classical
  obtain ⟨u, e, -⟩ := exists_ker (.id K) U
  obtain rfl : Mx.ker u = U := e.trans (le_antisymm (s (by rw [Rk.closure_left, Rk.self])) (Rk.le_closure_iff.2 (Rk.self _)))
  have act (γ : 𝔖) (u : Matrix α α K) v : γ • (u *ᵥ v) = u.map (γ • ·) *ᵥ (γ • v) := push_mulVec (MulSemiringAction.toRingHom 𝔖 K γ) u v
  have mem v : γ • v ∈ Mx.ker (u.map (γ • ·)) ↔ v ∈ Mx.ker u := by change _ *ᵥ _ = 0 ↔ u *ᵥ v = 0; rw [← act, smul_eq_zero_iff_eq]
  obtain ⟨Q, e⟩ := Weak.exists_odd_img (Z := Mx.ker (u.map (γ • ·))) (fun _ z => Submodule.map_le_iff_le_comap.1 (saturated_bot ((Rk.map_left ..).trans z)))
    fun g => (MulAction.surjective γ).forall.2 fun v m => by
    obtain ⟨c, unit, e⟩ := Weak.exists_swap C g (Set.countable_range (γ • v))
    refine (Submodule.smul_mem_iff_of_isUnit _ ((unit.map (emb C K)).map ev).op).1 (Set.mem_of_eq_of_mem (funext fun i => (e _ ⟨i, rfl⟩).symm.trans ?_) ((mem _).2 (k c v ((mem v).1 m))))
    simp only [Pi.smul_apply, smul_eq_mul, smul_mul', smul_inv_smul]
  refine ⟨Q, Submodule.ext fun v => ?_⟩
  rw [← mem, ← e]
  exact (MulAction.surjective γ⁻¹).exists.trans (exists_congr fun w => (act γ⁻¹ (Q.map od) w).symm.congr_left.trans inv_smul_eq_iff)

variable [big : Fact (X.IsBig H)]

section

open Summit.Near Summit.Model
open Summit.Model.Over hiding spread
open Weak.Conversion (toFlat)

variable (𝕋) in
noncomputable def mixed : 𝕋.base.C →+* 𝕋.base.flat.C := .comp regroupRingHom (.comp mk₃ ((Pi.constRingHom _ _).comp lifted))

omit [Fintype α] [Fintype β] in
theorem map_mixed (u : Matrix α β 𝕋.base.C) : u.map (mixed 𝕋) = (limitMatrix fun _ => u.map lifted).map regroupRingHom := rfl

set_option maxHeartbeats 800000 in
theorem excessOn_mixed (A : Space H 𝕋) (am : Transport.IsAmple (Y.all.rich H) p) {f : Y.F} {δ} {u : Matrix α _ 𝕋.base.C} {w : Matrix β _ 𝕋.base.C}
    (h : ∀ ⦃c σ q⦄, Covers.IsRatio p θ (b - a) (a - c) (ev (Y.embed f)) σ q → excessOn (u * A.R.act c a σ) (w * A.R.act c b q) ≤ δ)
    {σ q} (g : ample H c) (lt : θ' < θ) (r : Covers.IsRatio p θ' (b - a) (a - c) (Y.embed f) σ q) :
    excessOn (u.map (mixed 𝕋) * A.rows.act c a (Weak.spread (extend 𝕋) σ)) (w.map (mixed 𝕋) * A.rows.act c b (Weak.spread (extend 𝕋) q)) ≤ δ := by
  obtain ⟨cv, slim, x, y, rank, near⟩ := r
  rw [sub_add_sub_cancel] at y
  replace near := near.trans_lt lt
  have old {D s} m := ev_wide (fn_mem_wideSec (spread_mem (D := D) (s := s) (toFlat Y) (fun _ => rfl) m))
  rw [act_spread A x, act_spread A y]
  rw [← norm_spread (toFlat Y), ← norm_hom ev, map_sub, _root_.map_mul, show ev (Y.flat.embed ((toFlat Y).hom f)) = mk₃ fun _ => ev (Y.embed f) from move_mk₃ _ fun _ => Y.embed f] at near
  rw [← norm_fn_spread (toFlat Y), ← norm_hom ev] at rank
  replace x := old x; replace y := old y
  dsimp only [seen]
  generalize ev (Y.flat.fn (Weak.spread (toFlat Y) σ)) = σ, ev (Y.flat.fn (Weak.spread (toFlat Y) q)) = q at *
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨t, ⟨⟨p, thin⟩, size, ker⟩⟩ := ((Covers.eventually_narrow am (sub_pos.2 lt)).and (A.moved.lower g (half_pos pos))).exists
  have onto (ρ : _ → Y.Ring) (m : ∀ q, ρ q ∈ Y.all.sec ↑(t • Tests.Space.polar H)) (u : IsUnit (Y.seq ρ)) :
      Mx.rk (limitMatrix fun _ => A.moved.R.act c c 1) ≤ Mx.rk (limitMatrix (A.moved.R.act (lower c t) c <| ρ ·)) + ε := by
    have key q := A.moved.le_rk ker (Divisors.smul_mem p.le H.2) (m q)
    rw [show lower c t + t • Tests.Space.polar H = c from sub_add_cancel ..] at key
    have := le_of_tendsto_of_tendsto' ((tendsto_mk₃ (Y.fn <| ρ ·)).const_mul _) ((tendsto_limitMatrix _).add_const _) key
    rw [show ‖mk₃ (Y.fn <| ρ ·)‖ = 1 from isUnit_iff_rank.1 u] at this
    rw [tendsto_nhds_unique (tendsto_limitMatrix fun _ => A.moved.R.act c c 1) tendsto_const_nhds]
    exact size.trans (by linarith only [this])
  obtain ⟨τ, den, all⟩ := exists_dens big.out (s := ![σ, q]) (D := ![_, _]) (Fin.forall_fin_two.2 ⟨x, y⟩)
  have exact {b : Deg H} {β} (k : Y.NearSection₂ H ↑(b - c) β) : ∃ γ, Y.seq γ = Y.seq β ∧ ∀ q, γ q ∈ Y.all.sec ↑(b - lower c t) := by
    rw [Summit.Model.Over.lower, ← sub_add]; exact Covers.exists_seq_eq_mem_sec big.out p k
  obtain ⟨ρ, e, m⟩ := exact (b := c) (β := τ) (by rw [sub_self]; exact den.fat)
  obtain ⟨⟨_, k₁, e₁⟩, _, k₂, e₂⟩ := Fin.forall_fin_two.1 all
  obtain ⟨⟨β₁, f₁, m₁⟩, β₂, f₂, m₂⟩ := And.intro (exact k₁) (exact k₂)
  replace e₁ : σ * Y.seq ρ = Y.seq β₁ := by rwa [e, f₁]
  replace e₂ : q * Y.seq ρ = Y.seq β₂ := by rwa [e, f₂]
  have narrow : c - lower c t = t • Tests.Space.polar H := sub_sub_cancel ..
  have mem : Y.seq ρ ∈ Y.wideSec ↑(c - lower c t) := NearSection₂.mem (big := big.out) (.of_forall fun δ q => Y.sec_le (le_add_of_nonneg_right (smul_nonneg (δ.2.1 q).le big.out.nonneg)) (m q))
    (narrow ▸ Divisors.smul_mem p.le H.2)
  rw [← A.wide.mul_one x, ← A.wide.mul_one y, ← Matrix.mul_assoc, ← Matrix.mul_assoc, add_comm]
  refine (excessOn_mul _ _ _ (A.wide.act (lower c t) c (Y.seq ρ))).trans (add_le_add ?_ ?_)
  · rw [Products.Rough.ex_of_le (by rw [← A.wide.one_mul mem]; exact Mx.img_mul_le ..), dim_img_eq_rank, dim_img_eq_rank, ← map_one Y.seq, wide_seq A (β := 1) fun _ => A.R.one c, wide_seq A m]
    rw [Weak.Action.rk_map, Weak.Action.rk_map, sub_le_iff_le_add']; exact onto ρ (narrow ▸ m) (e ▸ den.unit)
  simp only [Matrix.mul_assoc, A.wide.mul g mem x, A.wide.mul g mem y, e₁, e₂, wide_seq A m₁, wide_seq A m₂]
  rw [map_mixed u, map_mixed w, ← Matrix.map_mul, ← Matrix.map_mul, excessOn_map, ← limitMatrix_mul₂, ← limitMatrix_mul₂]
  have small : ‖mk₃ ((fun _ => ev (Y.embed f)) * (Y.fn <| β₁ ·) - (Y.fn <| β₂ ·))‖ < θ := by
    rw [map_sub, _root_.map_mul]; change ‖_ * Y.seq β₁ - Y.seq β₂‖ < θ
    grw [← e₁, ← e₂, ← mul_assoc, ← sub_mul, OpField.rank_mul_le_left]; exact near
  have large : 1 - θ < ‖Y.seq β₁‖ := by rw [← e₁, rank_mul_unit (e ▸ den.unit)]; linarith only [rank, lt]
  refine le_of_tendsto (tendsto_excessOn ..) ?_
  filter_upwards [(tendsto_mk₃ _).eventually_le_const small, (tendsto_mk₃ (Y.fn <| β₁ ·)).eventually_const_le large] with i l k
  rw [← Matrix.map_mul, ← Matrix.map_mul, excessOn_map]
  exact h ⟨show Covers.Cvx _ from ((Covers.Cvx.of cv).add (Covers.Cvx.polar.smul p.le)).congr (by rw [Summit.Model.Over.lower]; module),
    show Covers.Cvx _ from ((Covers.Cvx.of slim).add thin).congr (by rw [Summit.Model.Over.lower]; module), m₁ i, by rw [sub_add_sub_cancel]; exact m₂ i, k, l⟩

end

open RamanujanBound (GrMod)
open scoped ENNReal

def RespectsRatios {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (p : Deg H) (θ : ℝ) (δ : ℝ≥0∞) (f : Y.Fn) (U : Submodule Kᵐᵒᵖ (M.obj a)) (U' : Submodule Kᵐᵒᵖ (M.obj b)) : Prop :=
  ∀ ⦃c σ q⦄, Covers.IsRatio p θ (b - a) (a - c) f σ q → Rk (U.comap (M.act c a (Y.all.of (a - c) σ)).hom) (U'.comap (M.act c b (Y.all.of (b - c) q)).hom) ≤ δ

variable {r : ℝ} {pos : 0 < r} {η δ ε : ℝ≥0∞} {A : Space H 𝕋} {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {Z : Rel M A.R} {ρ : A.Roof pos}
  {U : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)} {U' : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj b)}

variable (t Z ρ U) in
noncomputable def borne := Free.rows 𝕋.base pos ↑(a + t) ⊓ bwd (ρ.row a) (raised (mixed 𝕋) (fwd (Z.row a) U))

omit big in
theorem raised_mixed {V : Submodule 𝕋.base.Cᵐᵒᵖ (α → 𝕋.base.C)} (h : LiesOn (.range TestsBoundedBy.odd) V) : raised (mixed 𝕋) V = raised (values 𝕋) V := by
  obtain ⟨Q, l, e⟩ := h
  rw [raised, raised, ← e, grow_img, grow_img]
  exact congrArg _ (Matrix.ext fun i j => congrArg (fun x => regroupRingHom (mk₃ fun _ => x)) (lift_of_odd (l i j)))

theorem borne_const (g : ample H a) {S} (k : LiesOn (TestsBoundedBy.even '' (TestsBoundedBy.even '' S))ᶜ (fwd (Z.row a) U)) {z} (on : Lies S (UltraPower.mk late z)) {x} (m : x ∈ borne t Z ρ U) :
    𝕋.base.flat.fn (𝕋.base.flat.const z) • x ∈ borne t Z ρ U := by
  obtain ⟨⟨w, n, r⟩, Q, l, e⟩ := And.intro (mem_relationPreimage_iff.1 m.2) k
  have mem := Summit.Model.Over.const_mem_sub (Y := 𝕋.base.flat) z a
  refine ⟨by simpa using Free.smul_mem_rows mem m.1, mem_relationPreimage_iff.2 ⟨_, ?_, ρ.mem g mem r⟩⟩
  rw [rows_const, smul_mulVec, ρ.one r]
  rw [raised, ← e, grow_img] at n ⊢
  have comm (i j) : Commute (mixed 𝕋 (Q i j)) (ev (UltraPower.mk late z)) := (regroup_smul (UltraPower.mk late z)).1 ▸ Commute.map (f := regroupRingHom)
    ((((UltraPower.diag late).comp ((UltraPower.diag late).comp (UltraPower.diag late))).lies_iff.2 (lies_move lift (l i j))).apart (lies_move (lies_move on))
      (Set.disjoint_left.2 (Set.forall_mem_image.2 fun s n ⟨u, m, e⟩ => n ⟨u, m, lift.injective ((lift_even u).trans e)⟩))).commute
  obtain ⟨v, rfl⟩ := n
  exact ⟨ev (UltraPower.mk late z) • v, funext fun i => (Finset.sum_congr rfl fun j _ => (comm i j).left_comm (v j)).trans (Finset.mul_sum .univ ..).symm⟩

theorem ties_admissiblePolytope {N} (h : IsNearIsoToQuotients ⊤ U N η) (map : Z.IsMap) (g : ample H a) (onto : ∀ k, Rk ⊤ (U ⊓ bwd (Z.row a) ⊤ ⊔ N k) ≤ δ + δ) (fits : ρ.Fits t θ a) :
    IsNearIsoToQuotients (Free.rows 𝕋.base pos ↑(a + t)) (borne t Z ρ U) (borne t Z ρ <| N ·) (η + (δ + δ) + (.ofReal θ + .ofReal θ)) := by
  let R := (ρ.row a ⊓ (Free.rows 𝕋.base pos ↑(a + t)).comap (.fst ..)).comap (LinearEquiv.prodComm ..).1
  have e (S) : fwd R S = Free.rows 𝕋.base pos ↑(a + t) ⊓ bwd (ρ.row a) S := Submodule.ext fun x => mem_fwd.trans
    ⟨fun ⟨w, m, r⟩ => ⟨r.2, mem_relationPreimage_iff.2 ⟨w, m, r.1⟩⟩, fun k => let ⟨w, m, r⟩ := mem_relationPreimage_iff.1 k.2; ⟨w, m, r, k.1⟩⟩
  have all : Rk.closure (fwd (Z.row a) ⊤) = A.whole a := le_antisymm (saturated_iff_fg.2 (Mx.fg_img _) (by rw [Rk.closure_left]; exact Rk.eq_zero (Rel.le_whole (Z := Z) (S := ⊤))))
    (Rk.le_closure_iff.2 (map g).1)
  have top : raised (mixed 𝕋) (fwd (Z.row a) ⊤) = Mx.img (A.rows.act a a 1) := by rw [raised_mixed ⟨_, A.toAction.odd_one (A.R.one a), all.symm⟩, raised, all, Space.grow_whole]
  replace h : IsNearIsoToQuotients (bwd (Z.row a) ⊤) U (N · ⊓ bwd (Z.row a) ⊤) (η + (δ + δ)) := fun k => by
    simp only [IsNearIsoToQuotients, Transport.Frame.gauge_eq] at h ⊢
    refine ⟨le_add_left ?_, fun j => le_add_right ?_⟩
    · rw [← sup_inf_assoc_of_le _ inf_le_right, Rk.inf_self]; exact (Rk.mono_left le_top).trans (onto k)
    rw [← inf_assoc]; exact (Rk.inf_inf ..).trans (add_le_of_le_of_nonpos ((h k).2 j) (Rk.self _).le)
  replace h := h.fwd (map g).2 le_rfl (fun _ => inf_le_right) (Rk.self _).le
  have cut (V) : fwd (Z.row a) (V ⊓ bwd (Z.row a) ⊤) = fwd (Z.row a) V :=
    (fwd_mono inf_le_left).antisymm fun w m => let ⟨v, m, r⟩ := mem_fwd.1 m; mem_fwd.2 ⟨v, ⟨m, mem_relationPreimage_iff.2 ⟨w, trivial, r⟩⟩, r⟩
  simp only [cut, add_zero] at h
  simpa only [e, inf_of_le_left fits.total] using! (h.raised (mixed 𝕋)).fwd (Z := R) (δ := .ofReal θ)
    (Rk.eq_zero fun w m => let ⟨x, z, r⟩ := mem_relationPreimage_iff.1 m; fits.single.le (mem_fwd.2 ⟨x, z, r.1⟩)) (fun w m => let ⟨_, _, r⟩ := mem_relationPreimage_iff.1 m; top.ge ⟨w, ρ.one r.1⟩)
    (fun _ => raised_mono _ (fwd_mono le_top)) ((Rk.mono top.le fun w m => let ⟨x, z, r⟩ := mem_fwd.1 m; mem_relationPreimage_iff.2 ⟨x, trivial, r, z⟩).trans
      ((Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal fits.onto)))

theorem RespectsRatios.spread {f : Y.F} {x : ℝ} (h : RespectsRatios p θ (.ofReal x) (ev (Y.embed f)) U U') (am : Transport.IsAmple (Y.all.rich H) p) (z : 0 ≤ x) (map : Z.IsMap) (ga : ample H a)
    (gb : ample H b) (gc : ample H c) (lt : θ' < θ) {σ q} (r : Covers.IsRatio p θ' (b - a) (a - c) (Y.embed f) σ q) :
    Rk ((raised (mixed 𝕋) (fwd (Z.row a) U)).comap (Mx.lin (A.rows.act c a (Weak.spread (extend 𝕋) σ))))
      ((raised (mixed 𝕋) (fwd (Z.row b) U')).comap (Mx.lin (A.rows.act c b (Weak.spread (extend 𝕋) q)))) ≤ .ofReal x := by
  obtain ⟨⟨u, e₁, e₂⟩, w, f₁, f₂⟩ := And.intro (exists_ker (mixed 𝕋) (fwd (Z.row a) U)) (exists_ker (mixed 𝕋) (fwd (Z.row b) U'))
  have ker {K : Type} [OpField K] {i j} (u : Matrix (Fin i) (Fin i) K) (s : Matrix _ (Fin j) K) : Mx.ker (u * s) = (Mx.ker u).comap (Mx.lin s) := by ext; simp
  rw [← e₂, ← f₂, ← ker, ← ker, ← Rk.ofReal_real]
  refine ENNReal.ofReal_le_ofReal (excessOn_mixed A am (fun c σ q r => ENNReal.toReal_le_of_le_ofReal z ?_) gc lt r)
  have m := r.den; have n := r.num; rw [sub_add_sub_cancel] at n
  by_cases g : ample H c; swap; · exact (Rk.eq_zero fun _ _ => by simp [A.R.off q (g ·.1)]).trans_le bot_le
  rw [ker, ker, e₁, f₁, ← Rk.closure_comap, ← Rk.closure_comap, Rk.closure_left, Rk.closure_right]
  refine le_trans (Rk.mono (fun v k => by simpa [A.R.mul_one m] using k) fun v k => by simpa [A.R.mul_one n] using k) ((Rk.comap_comap (Mx.lin (A.R.act c c 1))
    ((fwd (Z.row a) U).comap (Mx.lin (A.R.act c a σ))) ((fwd (Z.row b) U').comap (Mx.lin (A.R.act c b q)))).trans_le ?_)
  refine (Rk.triangle _ (Z.image ⊤ c ⊓ _) _).trans ((add_le_add ((Rk.inf_inf ..).trans (add_nonpos (map g).1.le (Rk.self _).le)) ?_).trans_eq (zero_add _))
  refine le_trans (Rk.mono (X' := fwd (Z.row c) ((U ⊔ bwd (Z.row a) ⊥).comap (M.act c a (Y.all.of (a - c) σ)).hom))
    (fun w k => let ⟨v, _, r⟩ := mem_fwd.1 k.1; mem_fwd.2 ⟨v, mem_of_fwd (Z.mem g ga m r) k.2, r⟩) (Y' := fwd (Z.row c) (U'.comap (M.act c b (Y.all.of (b - c) q)).hom))
    fun w k => let ⟨v, k, r⟩ := mem_fwd.1 k; mem_fwd.2 ⟨_, k, Z.mem g gb n r⟩) (rk_fwd.trans ((Rk.triangle ..).trans ((add_le_add ?_ (h r)).trans_eq (zero_add _))))
  exact (Rk.comap_le ..).trans ((Rk.sup_le_add ..).trans (add_nonpos (Rk.self _).le ((Rk.anti_right bot_le).trans (map ga).2.le)))

set_option maxHeartbeats 800000 in
theorem RespectsRatios.carry {f : Y.F} {x : ℝ} (h : RespectsRatios p θ (.ofReal x) (ev (Y.embed f)) U U') (am : Transport.IsAmple (Y.all.rich H) p) (z : 0 ≤ x) (map : Z.IsMap) (ga : ample H a)
    (gb : ample H b) (gc : ample H c) (lt : θ' < θ) {σ q} (ratio : Covers.IsRatio p θ' (b - a) (a - c) (Y.embed f) σ q) (total : Free.rows 𝕋.base pos ↑(c + t) ≤ bwd (ρ.row c) ⊤)
    (single : fwd (ρ.row a) ⊥ = ⊥) (thick : ∀ s ∈ 𝕋.base.flat.all.sec ↑(a - c), 1 - θ' ≤ ‖𝕋.base.flat.fn s‖ →
      Rk (Free.rows 𝕋.base pos ↑(a + t)) ((Free.rows 𝕋.base pos ↑(c + t)).map (acts 𝕋 pos (𝕋.base.flat.fn s))) ≤ ε)
    {e : Deg H} {τ β} (m : β ∈ 𝕋.base.flat.all.sec ↑(b - e)) (close : ‖𝕋.base.flat.embed ((extend 𝕋).hom f) * τ - 𝕋.base.flat.fn β‖ ≤ θ) :
    Rk (Free.rows 𝕋.base pos ↑(e + t) ⊓ (borne t Z ρ U).comap (acts 𝕋 pos τ)) ((borne t Z ρ U').comap (acts 𝕋 pos (𝕋.base.flat.fn β))) ≤
      ε + .ofReal x + .ofReal (θ + θ) * Rk (Free.rows 𝕋.base pos ↑(b + t)) ⊥ := by
  have new {D s} := spread_mem (D := D) (s := s) (extend 𝕋) extend_eq
  have main := h.spread am z map ga gb gc lt ratio
  have near := ratio.near; have num := new ratio.num; have step := new ratio.den
  replace thick := thick _ step (ratio.rank.trans (norm_fn_spread ..).ge)
  rw [← norm_spread (extend 𝕋)] at near; rw [sub_add_sub_cancel] at num
  generalize Weak.spread (extend 𝕋) σ = σ, Weak.spread (extend 𝕋) q = q, 𝕋.base.flat.embed ((extend 𝕋).hom f) = f at num step near main thick close
  obtain ⟨w, ⟨u, eu⟩, ⟨v, ev⟩, small⟩ := Diagonal.exists_dvd_both (f * 𝕋.base.flat.fn σ - 𝕋.base.flat.fn q) (f * τ - 𝕋.base.flat.fn β)
  let E := Free.rows 𝕋.base pos ↑(c + t) ⊓ bwd (ρ.row c) ((raised (mixed 𝕋) (fwd (Z.row b) U')).comap (Mx.lin (A.rows.act _ b q)))
  have large : Rk (borne t Z ρ U) (E.map (acts 𝕋 pos (𝕋.base.flat.fn σ))) ≤ ε + .ofReal x := by
    refine (Rk.triangle ..).trans (add_le_add ((Rk.self_inf ..).trans_le ((Rk.mono_left inf_le_left).trans thick)) (le_trans (Rk.mono_left ?_) ((Rk.map_le ..).trans ((Rk.inf_inf ..).trans
      ((add_le_add (Rk.self _).le ((Rk.map_le ..).trans ((Rk.inf_inf ..).trans (add_le_add (Rk.self _).le ((Rk.comap_le ..).trans main))))).trans_eq (by simp))))))
    rintro _ ⟨k, x, o, rfl⟩
    obtain ⟨⟨w, -, r⟩, w', i, r'⟩ := And.intro (mem_relationPreimage_iff.1 (total o)) (mem_relationPreimage_iff.1 k.2)
    have diff := (ρ.row _).sub_mem r' (ρ.mem ga step r)
    obtain rfl : w' = A.rows.act _ _ σ *ᵥ w := sub_eq_zero.1 (single.le (mem_fwd.2 ⟨_, sub_self (𝕋.base.flat.fn σ • x), diff⟩))
    exact ⟨x, ⟨o, mem_relationPreimage_iff.2 ⟨w, i, r⟩⟩, rfl⟩
  refine (Rk.triangle ..).trans (add_le_add ((Rk.inf_inf ..).trans ((add_le_add (Rk.self _).le ((Rk.comap_le ..).trans large)).trans_eq (zero_add _))) ?_)
  grw [← Rk.map_left, ← show ‖w‖ ≤ θ + θ by linarith only [small, near, close, lt], ofReal_norm, ← Diagonal.gauge_share 𝕋.base.flat.C Rk (acts 𝕋 pos)
    ((UltraPower.mk_surjective late).forall.2 fun z _ => 𝕋.base.flat.fn_const z ▸ smul_rows (Summit.Model.Over.const_mem_sub z b)) ((Rk.top_bot_subtype _).symm.trans_ne ((Free.sheaf 𝕋.base pos H).finite (b + t))),
    ← Rk.anti_right (bot_le (a := borne t Z ρ U')), ← Rk.sup_self (_ ⊓ _)]
  refine Rk.mono_left ?_
  rintro _ ⟨y, ⟨o, x, k, (eq : 𝕋.base.flat.fn σ • x = τ • y)⟩, rfl⟩
  obtain ⟨_, i, r⟩ := mem_relationPreimage_iff.1 k.2
  refine Submodule.mem_sup.2 ⟨_, ⟨sub_mem (smul_rows m o) (smul_rows num k.1), u • x - v • y, ?_⟩, _, ⟨smul_rows num k.1, mem_relationPreimage_iff.2 ⟨_, i, ρ.mem gb num r⟩⟩, sub_add_cancel ..⟩
  change w • (u • x - v • y) = 𝕋.base.flat.fn β • y - 𝕋.base.flat.fn q • x
  rw [smul_sub, smul_smul, smul_smul, ← eu, ← ev, sub_smul, sub_smul, mul_smul, mul_smul, eq]; abel

end FormsAsCovers.Summit.Robustness.Compare
