import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.DefectConversion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.KoszulMapRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.NarrowFractions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.FinitelyManyRays

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix Values
open Summit.Near (EvenSiteBaseChange)
open Weak (ample spread_mem)
open RamanujanBound (GrMod)
open Transport.Frame (gauge_eq)
open Products.Rough (ex dm HasLengths)
open scoped ENNReal

variable {P K L V W α : Type} [Divisors P] [OpField K] [OpField L] [Fintype α] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] {η δ ε : ℝ≥0∞}

section

variable {Z : Submodule Kᵐᵒᵖ (V × W)} {A S U : Submodule Kᵐᵒᵖ V} {N : Bool → Submodule Kᵐᵒᵖ V}

theorem rk_fwd : Rk (fwd Z S) (fwd Z U) ≤ Rk S U := (Rk.map_le ..).trans ((Rk.inf_inf ..).trans (by rw [Rk.self, zero_add]; exact Rk.comap_le ..))

theorem mem_of_fwd {v w} (r : (v, w) ∈ Z) (m : w ∈ fwd Z S) : v ∈ S ⊔ bwd Z ⊥ := let ⟨u, m, k⟩ := mem_fwd.1 m
  Submodule.mem_sup.2 ⟨u, m, v - u, mem_relationPreimage_iff.2 ⟨_, sub_self w, sub_mem r k⟩, add_sub_cancel ..⟩

theorem IsNearIsoToQuotients.fwd (h : IsNearIsoToQuotients A S N η) (single : Rk (bwd Z ⊥) ⊥ = 0) (le : bwd Z ⊤ ≤ A) (sub : ∀ k, N k ≤ A) (onto : Rk A (bwd Z ⊤) ≤ δ) :
    IsNearIsoToQuotients (fwd Z ⊤) (fwd Z S) (fwd Z <| N ·) (η + (δ + δ)) := fun k => by
  simp only [IsNearIsoToQuotients, gauge_eq] at h ⊢
  have cut {U} (l : U ≤ A) := (Rk.self_inf U _).trans_le ((Rk.mono_left l).trans onto)
  refine ⟨le_trans (Rk.mono (fun w m => ?_) fun w m => ?_) (rk_fwd (Z := Z) |>.trans ((Rk.triangle ..).trans (add_le_add (h k).1
    ((Rk.sup_sup ..).trans (add_le_add (cut inf_le_right) (cut (sub k))))))), fun j => (Rk.mono_left (X' := Values.fwd Z (S ⊓ (N k ⊔ bwd Z ⊥))) ?_).trans ?_⟩
  · exact let ⟨v, _, r⟩ := mem_fwd.1 m; mem_fwd.2 ⟨v, le (mem_relationPreimage_iff.2 ⟨w, trivial, r⟩), r⟩
  · obtain ⟨_, m, r⟩ := mem_fwd.1 m
    obtain ⟨s, a, n, b, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨u, -, q⟩ := mem_relationPreimage_iff.1 a.2
    exact Submodule.mem_sup.2 ⟨u, ⟨mem_fwd.2 ⟨s, a.1.1, q⟩, mem_fwd.2 ⟨s, trivial, q⟩⟩, w - u, mem_fwd.2 ⟨n, b.1, by simpa using sub_mem r q⟩, add_sub_cancel ..⟩
  · exact fun w m => let ⟨v, s, r⟩ := mem_fwd.1 m.1; mem_fwd.2 ⟨v, ⟨s, mem_of_fwd r m.2⟩, r⟩
  grw [rk_fwd, Rk.triangle _ (S ⊓ N k), (h k).2, Rk.inf_inf, Rk.sup_le_add, Rk.anti_right (X := bwd Z ⊥) bot_le, single]; simp

variable (φ : K →+* L) {A S : Submodule Kᵐᵒᵖ (α → K)} {N : Bool → Submodule Kᵐᵒᵖ (α → K)}

variable (S) in
abbrev raised := grow φ (Rk.closure S)

omit [Fintype α] in
theorem saturated_closure (S : Submodule Kᵐᵒᵖ (α → K)) : Saturated (Rk.closure S) := fun _ z => Rk.le_closure_iff.2 (by simpa using z)

theorem fg_closure : (Rk.closure S).FG := saturated_iff_fg.1 (saturated_closure _)

theorem rk_raised : Rk (raised φ A) (raised φ S) = Rk A S := by
  rw [← ENNReal.toReal_eq_toReal_iff' (Rk.ne_top _ _) (Rk.ne_top _ _)]
  exact (ex_grow φ fg_closure fg_closure).trans (congrArg ENNReal.toReal (by simp))

theorem raised_mono (l : A ≤ S) : raised φ A ≤ raised φ S := (gc_grow φ).monotone_l (Rk.closure_mono l)

theorem exists_ker [DecidableEq α] (S) : ∃ u : Matrix α α K, Mx.ker u = Rk.closure S ∧ Mx.ker (u.map φ) = raised φ S := by
  obtain ⟨Q, h⟩ := Summit.Model.exists_shows (ι := (Rk.closure S).subtype) (by simp)
  have e : Mx.img Q = Rk.closure S := (saturated_closure S (by simpa using h.dense)).antisymm fun w m => ⟨w, h.fix ⟨w, m⟩⟩
  have idem : Q * Q = Q := Summit.Model.mulVec_ext fun v => (mulVec_mulVec ..).symm.trans (h.fix ⟨_, e.le ⟨v, rfl⟩⟩)
  have ker {K : Type} [OpField K] {Q : Matrix α α K} (i : Q * Q = Q) : Mx.ker (1 - Q) = Mx.img Q := Submodule.ext fun v =>
    ⟨fun z => ⟨v, by simpa [sub_mulVec, sub_eq_zero, eq_comm] using z⟩, by rintro ⟨v, rfl⟩; simp [one_sub_mul, i]⟩
  exact ⟨1 - Q, (ker idem).trans e, by rw [raised, ← e, grow_img, ← ker (Q := Q.map φ) (by rw [← Matrix.map_mul, idem])]; exact congrArg _ ((map_sub φ.mapMatrix ..).trans (by simp))⟩

theorem IsNearIsoToQuotients.raised (h : IsNearIsoToQuotients A S N η) : IsNearIsoToQuotients (raised φ A) (raised φ S) (raised φ <| N ·) η := fun k => by
  simp only [IsNearIsoToQuotients, gauge_eq] at h ⊢
  refine ⟨(Rk.anti_right (sup_le_sup_right (le_inf (raised_mono φ inf_le_left) (raised_mono φ inf_le_right)) _)).trans (le_of_eq_of_le ?_ ((Rk.anti_right
    (sup_le_sup (Rk.le_closure _) (Rk.le_closure _))).trans (h k).1)), fun j => (Rk.triangle _ (Compare.raised φ (S ⊓ N k)) _).trans ?_⟩
  · rw [← (gc_grow φ).l_sup, ← ENNReal.toReal_eq_toReal_iff' (Rk.ne_top _ _) (Rk.ne_top _ _)]
    exact (ex_grow φ fg_closure (fg_closure.sup fg_closure)).trans (congrArg ENNReal.toReal (by simp))
  have := Rk.add_of_le (X := Compare.raised φ S) inf_le_left (le_inf (raised_mono φ inf_le_left) (raised_mono φ (inf_le_right (b := N k))))
  rw [Rk.self_inf, rk_raised, rk_raised, Rk.self_inf] at this
  replace this := ENNReal.le_of_add_le_add_right (Rk.ne_top _ _) (((add_comm ..).trans this).trans (zero_add _).symm).le
  grw [rk_raised, (h k).2, this, zero_add]

end

variable {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c e t : Deg H} {θ r : ℝ} {pos : 0 < r} [Fact (X.IsBig H)] {A : Space H 𝕋}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} (Z : Rel M A.R) (ρ : A.Roof pos) {U : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)} {U' : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj b)}

variable (t U) in
def carried := Free.rows 𝕋.base pos ↑(a + t) ⊓ bwd (ρ.row a) (raised (values 𝕋) (fwd (Z.row a) U))

def Takes {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (θ : ℝ) (δ : ℝ≥0∞) (f : Y.Fn) (U : Submodule Kᵐᵒᵖ (M.obj a)) (U' : Submodule Kᵐᵒᵖ (M.obj b)) : Prop :=
  ∀ (γ : 𝔖) ⦃c σ q⦄, σ ∈ Y.all.sec ↑(a - c) → q ∈ Y.all.sec ↑(b - c) → ‖γ • f * Y.fn σ - Y.fn q‖ ≤ θ →
    Rk (U.comap (M.act c a (Y.all.of (a - c) σ)).hom) (U'.comap (M.act c b (Y.all.of (b - c) q)).hom) ≤ δ

variable {Z ρ}

theorem act_one_mulVec_mem_row {x w} (g : ample H b) (l : a.1 ≤ b.1) (m : (x, w) ∈ ρ.row a) : (x, A.rows.act a b 1 *ᵥ w) ∈ ρ.row b := by
  simpa only [map_one, one_smul] using ρ.mem g (𝕋.base.flat.all.one (sub_nonneg.2 l)) m

theorem rows_mono (l : a.1 ≤ b.1) : Free.rows 𝕋.base pos ↑(a + t) ≤ Free.rows 𝕋.base pos ↑(b + t) := fun x m => by
  convert Free.smul_mem_rows (𝕋.base.flat.all.one (sub_nonneg.2 l)) m using 2; exacts [by push_cast; abel, by rw [map_one, one_smul]]

theorem carried_mono (p : ample H a) (q : ample H b) (l : a.1 ≤ b.1) (le : U ≤ U'.comap (M.act a b (Y.all.of (b - a) 1)).hom) : carried t Z ρ U ≤ carried t Z ρ U' := by
  refine inf_le_inf (rows_mono l) fun x m => ?_
  obtain ⟨w, m, r⟩ := mem_relationPreimage_iff.1 m
  refine mem_relationPreimage_iff.2 ⟨_, ?_, act_one_mulVec_mem_row q l r⟩
  rw [Space.rows_one l]
  refine (gc_grow _).monotone_l (Submodule.map_le_iff_le_comap.2 ?_) ((grow_map (f := Mx.lin (A.R.act a b 1)) (f' := Mx.lin _) (push_mulVec _ _) _).ge ⟨w, m, rfl⟩)
  rw [← Rk.closure_comap]
  exact Rk.closure_mono fun w m => let ⟨_, m, r⟩ := mem_fwd.1 m; mem_fwd.2 ⟨_, le m, Z.mem p q (Y.all.one (sub_nonneg.2 l)) r⟩

theorem carried_const (p : ample H a) (z) {x} (m : x ∈ carried t Z ρ U) : 𝕋.base.flat.fn (𝕋.base.flat.const z) • x ∈ carried t Z ρ U := by
  obtain ⟨w, n, r⟩ := mem_relationPreimage_iff.1 m.2
  have mem := Summit.Model.Over.const_mem_sub (Y := 𝕋.base.flat) z a
  refine ⟨by simpa using Free.smul_mem_rows mem m.1, mem_relationPreimage_iff.2 ⟨_, ?_, ρ.mem p mem r⟩⟩
  obtain ⟨u, -, e⟩ := exists_ker (values 𝕋) (fwd (Z.row a) U)
  rw [← e] at n ⊢
  rw [rows_const, smul_mulVec, ρ.one r]
  have comm (k) : Commute (values 𝕋 k) (ev (UltraPower.mk late z)) := (congrArg (Commute · _) ((congrArg (regroup • ·) (move_mk₃ TestsBoundedBy.odd fun _ => k)).symm.trans
    (regroup_smul _).2.2)).mpr (commute_evenEmbedding_oddEmbedding ..).symm
  exact funext fun i => ((Finset.sum_congr rfl fun j _ => (comm (u i j)).left_comm (w j)).trans (Finset.mul_sum .univ ..).symm).trans (mul_eq_zero_of_right _ (congrFun n i))

theorem single_of_le (free : A.R.Kernels a e 0) (g : ample H (a + e)) (l : 0 ≤ e.1) (z : fwd (ρ.row (a + e)) ⊥ = ⊥) : fwd (ρ.row a) ⊥ = ⊥ := by
  have le : a.1 ≤ (a + e).1 := le_add_of_nonneg_right l
  have rank := Products.Rough.dim_map_eq_sub_dim_inf_ker (Mx.lin (A.rows.act a (a + e) 1)) (Mx.img (A.rows.act a a 1))
  rw [← Mx.img_mul, A.rows.mul_one (𝕋.base.flat.all.one (sub_nonneg.2 le)), dim_img_eq_rank, dim_img_eq_rank] at rank
  have eq {b : Deg H} (l : a.1 ≤ b.1) : Mx.rk (A.rows.act a b 1) = Mx.rk (A.R.act a b 1) := by rw [Space.rows_one l, Weak.Action.rk_map]
  refine bot_unique (le_trans (b := Mx.img (A.rows.act a a 1) ⊓ Mx.ker (A.rows.act a (a + e) 1)) (fun w m => ?_) (saturated_bot ?_))
  · exact let ⟨x, n, r⟩ := mem_fwd.1 m; ⟨⟨w, ρ.one r⟩, z.le (mem_fwd.2 ⟨x, n, act_one_mulVec_mem_row g le r⟩)⟩
  rw [← Rk.ofReal_real, ENNReal.ofReal_eq_zero]
  have : Mx.rk (A.R.act a a 1) ≤ Mx.rk (A.R.act a (a + e) 1) + 0 := free 1 (Y.all.one l) (by simp)
  change dm _ ≤ _; simp only [Mx.ker] at rank ⊢; linarith only [rank, this, eq le, eq le_rfl]

theorem ties_transferred_family {N} (h : IsNearIsoToQuotients ⊤ U N η) (map : Z.IsMap) (g : ample H a) (onto : Rk ⊤ (bwd (Z.row a) ⊤) ≤ δ) (fits : ρ.Fits t θ a) :
    IsNearIsoToQuotients (Free.rows 𝕋.base pos ↑(a + t)) (carried t Z ρ U) (carried t Z ρ <| N ·) (η + (δ + δ) + (.ofReal θ + .ofReal θ)) := by
  let R := (ρ.row a ⊓ (Free.rows 𝕋.base pos ↑(a + t)).comap (.fst ..)).comap (LinearEquiv.prodComm ..).1
  have e (S) : fwd R S = Free.rows 𝕋.base pos ↑(a + t) ⊓ bwd (ρ.row a) S := Submodule.ext fun x => mem_fwd.trans
    ⟨fun ⟨w, m, r⟩ => ⟨r.2, mem_relationPreimage_iff.2 ⟨w, m, r.1⟩⟩, fun k => let ⟨w, m, r⟩ := mem_relationPreimage_iff.1 k.2; ⟨w, m, r, k.1⟩⟩
  have all : Rk.closure (fwd (Z.row a) ⊤) = A.whole a := le_antisymm (saturated_iff_fg.2 (Mx.fg_img _) (by rw [Rk.closure_left]; exact Rk.eq_zero (Rel.le_whole (Z := Z) (S := ⊤))))
    (Rk.le_closure_iff.2 (map g).1)
  have top : raised (values 𝕋) (fwd (Z.row a) ⊤) = Mx.img (A.rows.act a a 1) := by rw [raised, all, Space.grow_whole]
  simpa only [e, inf_of_le_left fits.total] using! ((h.fwd (map g).2 le_top (fun _ => le_top) onto).raised (values 𝕋)).fwd (Z := R) (δ := .ofReal θ)
    (Rk.eq_zero fun w m => let ⟨x, z, r⟩ := mem_relationPreimage_iff.1 m; fits.single.le (mem_fwd.2 ⟨x, z, r.1⟩)) (fun w m => let ⟨_, _, r⟩ := mem_relationPreimage_iff.1 m; top.ge ⟨w, ρ.one r.1⟩)
    (fun _ => raised_mono _ (fwd_mono le_top)) ((Rk.mono top.le fun w m => let ⟨x, z, r⟩ := mem_fwd.1 m; mem_relationPreimage_iff.2 ⟨x, trivial, r, z⟩).trans
      ((Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal fits.onto)))

theorem Takes.spread {f : Y.F} {x : ℝ} (h : Takes θ (.ofReal x) (Y.embed f) U U') (z : 0 ≤ x) (map : Z.IsMap) (ga : ample H a) (gb : ample H b) (gc : ample H c) {σ q}
    (m : σ ∈ Y.all.sec ↑(a - c)) (n : q ∈ Y.all.sec ↑(b - c)) (near : ‖Y.embed f * Y.fn σ - Y.fn q‖ < θ) :
    Rk ((raised (values 𝕋) (fwd (Z.row a) U)).comap (Mx.lin (A.rows.act c a (Weak.spread (extend 𝕋) σ))))
      ((raised (values 𝕋) (fwd (Z.row b) U')).comap (Mx.lin (A.rows.act c b (Weak.spread (extend 𝕋) q)))) ≤ .ofReal x := by
  obtain ⟨⟨u, e₁, e₂⟩, w, f₁, f₂⟩ := And.intro (exists_ker (values 𝕋) (fwd (Z.row a) U)) (exists_ker (values 𝕋) (fwd (Z.row b) U'))
  have ker {K : Type} [OpField K] {i j} (u : Matrix (Fin i) (Fin i) K) (s : Matrix _ (Fin j) K) : Mx.ker (u * s) = (Mx.ker u).comap (Mx.lin s) := by ext; simp
  rw [← e₂, ← f₂, ← ker, ← ker, ← Rk.ofReal_real]
  refine ENNReal.ofReal_le_ofReal (excessOn_spread A (fun γ c σ q m n near => ENNReal.toReal_le_of_le_ofReal z ?_) gc m n near)
  by_cases g : ample H c; swap; · exact (Rk.eq_zero fun _ _ => by simp [A.R.off q (g ·.1)]).trans_le bot_le
  rw [ker, ker, e₁, f₁, ← Rk.closure_comap, ← Rk.closure_comap, Rk.closure_left, Rk.closure_right]
  refine le_trans (Rk.mono (fun v k => by simpa [A.R.mul_one m] using k) fun v k => by simpa [A.R.mul_one n] using k) ((Rk.comap_comap (Mx.lin (A.R.act c c 1))
    ((fwd (Z.row a) U).comap (Mx.lin (A.R.act c a σ))) ((fwd (Z.row b) U').comap (Mx.lin (A.R.act c b q)))).trans_le ?_)
  refine (Rk.triangle _ (Z.image ⊤ c ⊓ _) _).trans ((add_le_add ((Rk.inf_inf ..).trans (add_nonpos (map g).1.le (Rk.self _).le)) ?_).trans_eq (zero_add _))
  refine le_trans (Rk.mono (X' := fwd (Z.row c) ((U ⊔ bwd (Z.row a) ⊥).comap (M.act c a (Y.all.of (a - c) σ)).hom))
    (fun w k => let ⟨v, _, r⟩ := mem_fwd.1 k.1; mem_fwd.2 ⟨v, mem_of_fwd (Z.mem g ga m r) k.2, r⟩) (Y' := fwd (Z.row c) (U'.comap (M.act c b (Y.all.of (b - c) q)).hom))
    fun w k => let ⟨v, k, r⟩ := mem_fwd.1 k; mem_fwd.2 ⟨_, k, Z.mem g gb n r⟩) (rk_fwd.trans ((Rk.triangle ..).trans ((add_le_add ?_ (h γ m n near)).trans_eq (zero_add _))))
  exact (Rk.comap_le ..).trans ((Rk.sup_le_add ..).trans (add_nonpos (Rk.self _).le ((Rk.anti_right bot_le).trans (map ga).2.le)))

variable (𝕋 pos) in
abbrev acts := Module.toModuleEnd 𝕋.base.flat.Cᵐᵒᵖ (S := 𝕋.base.flat.Fn) (Free.FreeAmbientModule 𝕋.base pos)

theorem smul_rows {s x} (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) (k : x ∈ Free.rows 𝕋.base pos ↑(a + t)) : 𝕋.base.flat.fn s • x ∈ Free.rows 𝕋.base pos ↑(b + t) := by
  convert Free.smul_mem_rows m k using 2; push_cast; abel

set_option maxHeartbeats 800000 in
theorem Takes.carry {f : Y.F} {x : ℝ} {n : ℕ} {V : Submodule _ (M.obj (a + n • e + e))} (h : Takes θ (.ofReal x) (Y.embed f) V U') (z : 0 ≤ x) (map : Z.IsMap) (ga : ample H a) (gb : ample H b)
    (cv : IsConvex e.1) (up : 0 ≤ e.1) (le : carried t Z ρ U ≤ carried t Z ρ V) (single : fwd (ρ.row (a + n • e + e)) ⊥ = ⊥) {σ q} (den : σ ∈ Y.all.sec e)
    (num : q ∈ Y.all.sec ↑(b - (a + n • e))) (unit : IsUnit (Y.fn σ)) (near : ‖Y.embed f * Y.fn σ - Y.fn q‖ < θ) (many : Rk (Free.rows 𝕋.base pos ↑(a + n • e + t)) ⊥ < n * ε)
    {τ β} (m : β ∈ 𝕋.base.flat.all.sec ↑(b - c)) (close : ‖𝕋.base.flat.embed ((extend 𝕋).hom f) * τ - 𝕋.base.flat.fn β‖ ≤ θ) :
    Rk (Free.rows 𝕋.base pos ↑(c + t) ⊓ (carried t Z ρ U).comap (acts 𝕋 pos τ)) ((carried t Z ρ U').comap (acts 𝕋 pos (𝕋.base.flat.fn β))) ≤
      ε + .ofReal x + .ofReal (θ + θ) * Rk (Free.rows 𝕋.base pos ↑(b + t)) ⊥ := by
  have g (k) := ample_ray ga cv k
  have new {D s} := spread_mem (D := D) (s := s) (extend 𝕋) extend_eq
  have step := Summit.Model.Over.mem_step den
  let D (k : ℕ) := Free.rows 𝕋.base pos ↑(a + k • e + t) ⊓ bwd (ρ.row (a + k • e)) ⊤
  have next {s} (m : s ∈ 𝕋.base.flat.all.sec e) (k) : (D k).map (acts 𝕋 pos (𝕋.base.flat.fn s)) ≤ D (k + 1) := Submodule.map_le_iff_le_comap.2 fun x o =>
    have m : s ∈ 𝕋.base.flat.all.sec ↑(a + (k + 1) • e - (a + k • e)) := by rwa [show a + (k + 1) • e - (a + k • e) = e by module]
    ⟨smul_rows m o.1, let ⟨_, _, r⟩ := mem_relationPreimage_iff.1 o.2; mem_relationPreimage_iff.2 ⟨_, trivial, ρ.mem (g _) m r⟩⟩
  have foot := gauge_foot (G := Rk) (U := D) (n := n) (ε := ε) (monotone_nat_of_le_succ fun k => by
    simpa only [map_one, Module.End.one_eq_id, Submodule.map_id] using next (𝕋.base.flat.all.one up) k)
    (IsUnit.map (acts 𝕋 pos) (isUnit_iff_rank.2 (.trans (by simpa using norm_spread (extend 𝕋) 0 0 σ) (isUnit_iff_rank.1 unit)) : IsUnit (𝕋.base.flat.fn (Weak.spread (extend 𝕋) σ))))
    (by rw [Finset.sum_eq_zero fun k _ => Rk.eq_zero (next (new den) k), add_zero]; exact (Rk.mono_left inf_le_left).trans_lt many)
  have main := h.spread z map ((ample H).add (g n) cv) gb (g n) (step _) num near
  rw [← norm_spread (extend 𝕋)] at near
  replace num := new num; replace step := new (step (a + n • e))
  generalize Weak.spread (extend 𝕋) σ = σ, Weak.spread (extend 𝕋) q = q, 𝕋.base.flat.embed ((extend 𝕋).hom f) = f at num step near main foot close
  obtain ⟨w, ⟨u, eu⟩, ⟨v, ev⟩, small⟩ := Diagonal.exists_dvd_both (f * 𝕋.base.flat.fn σ - 𝕋.base.flat.fn q) (f * τ - 𝕋.base.flat.fn β)
  let E := Free.rows 𝕋.base pos ↑(a + n • e + t) ⊓ bwd (ρ.row (a + n • e)) ((raised (values 𝕋) (fwd (Z.row b) U')).comap (Mx.lin (A.rows.act _ b q)))
  have large : Rk (carried t Z ρ U) (E.map (acts 𝕋 pos (𝕋.base.flat.fn σ))) ≤ ε + .ofReal x := by
    refine (Rk.triangle ..).trans (add_le_add ((Rk.self_inf ..).trans_le ((Rk.mono_left ?_).trans foot)) (le_trans (Rk.mono_left ?_) ((Rk.map_le ..).trans ((Rk.inf_inf ..).trans
      ((add_le_add (Rk.self _).le ((Rk.map_le ..).trans ((Rk.inf_inf ..).trans (add_le_add (Rk.self _).le ((Rk.comap_le ..).trans main))))).trans_eq (by simp))))))
    · dsimp only [D]; rw [zero_smul, add_zero]; exact inf_le_inf_left _ (relationPreimage_mono_right le_top)
    rintro _ ⟨k, x, o, rfl⟩
    obtain ⟨⟨w, -, r⟩, w', i, r'⟩ := And.intro (mem_relationPreimage_iff.1 o.2) (mem_relationPreimage_iff.1 (le k).2)
    have diff := (ρ.row _).sub_mem r' (ρ.mem ((ample H).add (g n) cv) step r)
    obtain rfl : w' = A.rows.act _ _ σ *ᵥ w := sub_eq_zero.1 (single.le (mem_fwd.2 ⟨_, sub_self (𝕋.base.flat.fn σ • x), diff⟩))
    exact ⟨x, ⟨o.1, mem_relationPreimage_iff.2 ⟨w, i, r⟩⟩, rfl⟩
  refine (Rk.triangle ..).trans (add_le_add ((Rk.inf_inf ..).trans ((add_le_add (Rk.self _).le ((Rk.comap_le ..).trans large)).trans_eq (zero_add _))) ?_)
  grw [← Rk.map_left, ← show ‖w‖ ≤ θ + θ by linarith only [small, near, close], ofReal_norm, ← Diagonal.gauge_share 𝕋.base.flat.C Rk (acts 𝕋 pos)
    ((UltraPower.mk_surjective late).forall.2 fun z _ => 𝕋.base.flat.fn_const z ▸ smul_rows (Summit.Model.Over.const_mem_sub z b)) ((Rk.top_bot_subtype _).symm.trans_ne ((Free.sheaf 𝕋.base pos H).finite (b + t))),
    ← Rk.anti_right (bot_le (a := carried t Z ρ U')), ← Rk.sup_self (_ ⊓ _)]
  refine Rk.mono_left ?_
  rintro _ ⟨y, ⟨o, x, k, (eq : 𝕋.base.flat.fn σ • x = τ • y)⟩, rfl⟩
  obtain ⟨_, i, r⟩ := mem_relationPreimage_iff.1 k.2
  refine Submodule.mem_sup.2 ⟨_, ⟨sub_mem (smul_rows m o) (smul_rows num k.1), u • x - v • y, ?_⟩, _, ⟨smul_rows num k.1, mem_relationPreimage_iff.2 ⟨_, i, ρ.mem gb num r⟩⟩, sub_add_cancel ..⟩
  change w • (u • x - v • y) = 𝕋.base.flat.fn β • y - 𝕋.base.flat.fn q • x
  rw [smul_sub, smul_smul, smul_smul, ← eu, ← ev, sub_smul, sub_smul, mul_smul, mul_smul, eq]; abel

end FormsAsCovers.Summit.Robustness.Compare
