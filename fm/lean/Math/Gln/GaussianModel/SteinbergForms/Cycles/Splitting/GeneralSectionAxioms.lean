import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.EdgeCovering
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.StarMerging
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.SmallCokernel
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.Skoda

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Leaves
open Flat (delta stems widths)
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P I J C : Type} [MulAction G P] [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J]
  [Fintype C] [DecidableEq C] {S : Variety Ω G P} [S.Smooth] {F : S.Ground} {ε η K : ℝ} {β : Cell G}
set_option linter.unusedSectionVars false

local notation "𝔽" => Finset.map Function.Embedding.some (univ : Finset (Fin (2 * G.m)))

theorem Flags.abs_sub_le (Φ : Flags Ω I) {X B : Ω.Sub Unit} {s : Finset I} {u f : ℝ} (pos : 0 < u) (o : ∀ i ∉ s, On (Φ.sites i)ᶜ X ∧ On (Φ.sites i)ᶜ B)
    (h : dist (exc (s.inf Φ.space ⊓ X) B / (u * s.prod Φ.w)) f < ε / u) : |exc (Φ.corner Φ.one s ⊓ X) B - f * (u * ∏ i, Φ.w i)| ≤ ε * ∏ i, Φ.w i := by
  have a := Φ.prod_pos s; have b := Φ.prod_pos sᶜ
  replace o (i) (m : i ∈ sᶜ) := o i (mem_compl.1 m)
  rw [Real.dist_eq, div_sub' (mul_pos pos a).ne', abs_div, abs_of_pos (mul_pos pos a), div_lt_iff₀ (mul_pos pos a), mul_comm _ f] at h
  rw [Flags.corner, inf_right_comm, excess_inf_eq_mul_rank (Class.inf _ (Class.finsetInf _ fun i m => Φ.on_far (notMem_compl.2 m) (Φ.on_space i)) (Φ.on_away (o · · |>.1)))
    (Φ.on_away (o · · |>.2)) (Φ.on_inf Φ.on_one), Φ.rk_inf_one, ← prod_mul_prod_compl s, ← mul_assoc u, ← mul_assoc f, ← sub_mul, abs_mul, abs_of_pos b]
  grw [h]; exact le_of_eq (by field_simp)

theorem Regular.congr {A B A' B' : Finset I → Ω.Sub Unit} (h : Regular A B ε) (a : ∀ s, A s = A' s) (b : ∀ s, B s = B' s) (e : ε = η) : Regular A' B' η :=
  funext a ▸ funext b ▸ e ▸ h

variable (F) in
structure Base where
  (M T : Tuple Ω G P (Fin 2))
  ψ : Fin 2 → Cell G
  (U V : Set Site)
  countable : (U ∪ V).Countable
  apart : (T.frame 0).sites ⊆ U ∧ (T.frame 1).sites ⊆ V ∧ Disjoint U V ∧ Disjoint (U ∪ V) M.sites
  mem (k) : M.frame k ∈ F.frames ∧ T.frame k ∈ F.frames
  fits (k) : S.Fits (M.frame k) (ψ k) ∧ S.Fits (T.frame k) (ψ k)

variable (J) in
structure Setup (b : Base F) where
  L : Leaves Ω G P (Option (Fin (2 * G.m)) ⊕ J) (Fin 2)
  γ : Finset (Option (Fin (2 * G.m))) → Cell G
  off : L.Off F (b.U ∪ b.V ∪ b.M.sites)
  fits (k s) : S.Fits (b.M.frame k) (γ s)
  marks : L.marks = Sum.elim (fun _ => univ) fun _ => {0}
  range (j) : L.range (.inr j) = L.space (.inr j)

namespace Setup
variable {b : Base F} (u : Setup J b)

def scene {p} (v : Pick.Valid p u.L F.const (b.U ∪ b.V ∪ b.M.sites)) : Scene (Fin (2 * G.m)) J F :=
  ⟨b.M, b.T, b.ψ, u.L, p, b.U, b.V, u.γ, u.off, v, b.apart, b.mem, fun k => ⟨(b.fits k).1, (b.fits k).2, u.fits k⟩, u.marks⟩

def general : Filter (Pick Ω G (Option (Fin (2 * G.m)) ⊕ J) (Fin 2)) := u.L.picks F.const ⊓ (stems G _ _).comap Pick.cell

theorem tendsto_cell : Tendsto Pick.cell u.general (stems G _ _) := tendsto_inf_right tendsto_comap
theorem off_M : u.L.Off F b.M.sites := { u.off with off i k := (u.off.off i k).mono_left le_sup_right }

theorem hang {E : Type} [Fintype E] (W : Forest G (Fin 2) E) (s : ∀ c, (W.cell c).supp ⊆ S.nhd) (l : ∀ k a, S.bound * W.load k a < (b.M.frame k).width a) :
    Hang F (b.U ∪ b.V ∪ b.M.sites) u.L W b.M.frame id := ⟨u.off, b.countable.union b.M.countable,
  ⟨⟨fun k => F.subset (b.mem k).1, b.M.disjoint⟩, (small_of <| s ·), (l · · |>.le)⟩, fun k => ⟨(b.mem k).1, le_sup_of_le_right (b.M.subset_sites k)⟩, l⟩

variable (G) in
def bare : Forest G (Fin 2) Empty := ⟨nofun, nofun, nofun, nofun, 0, nofun⟩

theorem hang_bare : Hang F (b.U ∪ b.V ∪ b.M.sites) u.L (bare G) b.M.frame id := u.hang _ nofun fun _ a => by simpa [Forest.load] using Frame.width_pos _ a

theorem tendsto_star (s : Finset _) : Tendsto (fun p => exc (s.inf u.L.space ⊓ b.M.space) (s.sup (u.L.thinLeafRelation b.M.frame p.cell)) / (b.M.unit * s.prod (u.L.jets p.cell)))
    u.general (𝓝 (∏ k, G.vol (widths u.L b.M id s k))) := by
  obtain ⟨c, m, h⟩ := tendsto_diagonal u.off_M (fun k => (b.fits k).1.mono (Cell.zero_le _)) s
  obtain rfl : c = 0 := by simpa using m
  simpa [Tuple.space, inf_two, Function.comp_def] using h.comp u.tendsto_cell

theorem drift {f} (l : delta f univ univ ≤ η) (pos : 0 < ε) (h : ∀ s, Tendsto (fun α => exc ((s.map .inl).inf u.L.space ⊓ (b.M.frame 0).D (b.M.frame 1) (u.γ s))
    ((s.map .inl).sup (u.L.thinLeafRelation b.M.frame α)) / (b.M.unit * (s.map .inl).prod (u.L.jets α))) (stems G _ _) (𝓝 (f s))) :
    ∀ᶠ p in u.general, ∀ v, letI s := u.scene (p := p) v
      s.Good ε K → exc (s.A univ) (cut s.A s.B univ univ) ≤ (η * b.M.unit + 2 ^ (2 * G.m + 2) * ε) * ∏ i, s.eqs.w i := by
  filter_upwards [eventually_all.2 fun s => Metric.tendsto_nhds.1 ((h s).comp u.tendsto_cell) _ (div_pos pos b.M.unit_pos)] with p near v g
  set s := u.scene v
  have reg := (s.fan.regular_face s.base_A s.base_B g.mono s.mono_B g.bare ∅).1
  simp only [inf_empty, sup_empty, inf_top_eq, sup_bot_eq, prod_empty, mul_one] at reg
  simp only [inf_map, sup_map, Finset.prod_map] at near
  have key := (abs_le.1 (reg.abs_sub_le g.mono s.mono_B (fun t => s.eqs.abs_sub_le b.M.unit_pos (fun i n => ⟨s.valid.off_of s.off (s.on_D _) _,
    Class.finsetSup _ fun _ m => s.valid.on_compl_flag_sites_relation_of_ne s.off s.sub_M (Sum.inl_injective.ne (ne_of_mem_of_not_mem m n))⟩) (near t)) (subset_refl univ))).2
  have w := s.eqs.prod_pos univ
  simp only [card_univ, Fintype.card_option, Fintype.card_fin] at key
  rw [pow_succ']; nlinarith [mul_pos b.M.unit_pos w]

theorem span (col : J → C) (card : Fintype.card C = 2 * G.m + 1) (h : Hang F (b.U ∪ b.V ∪ b.M.sites) u.L (edge β) b.M.frame id) (pη : 0 ≤ η) (pos : 0 < ε)
    (coh : ∀ K : Finset C, letI e := (Function.Embedding.subtype (col · ∈ K)).trans .inr; ∀ᶠ p in u.L.picks F.const, ∀ k ∈ Icc 1 (Fintype.card {j // col j ∈ K}),
      (u.L.twigs (edge β) (fun _ => 0) e ∅ p.cell).coh (u.L.frames b.M.frame e ∅) (p.two ∘ e) k ≤ η * ∏ j, u.L.jets p.cell (e j)) :
    ∀ᶠ p in u.general, ∀ v, letI s := u.scene (p := p) v
      exc (s.M.space ⊓ univ.inf s.fan.two) (s.D β ⊔ univ.sup s.fan.one ⊔ univ.sup fun a => s.M.space ⊓ univ.inf s.fan.two ⊓
        ({j | col j = a} : Finset J).inf (s.D β ⊔ s.fan.tie ·)) ≤ (2 ^ Fintype.card C * η + ε) * ∏ j, s.fan.w j := by
  obtain ⟨δ, pd, small⟩ := exists_pos_mul_lt pos (((2 ^ Fintype.card C + Fintype.card C) * 8 ^ Fintype.card J + 2 ^ Fintype.card J) * (2 * 2 ^ Fintype.card C))
  have reg {E : Type} [Fintype E] {W : Forest G _ E} (h : Hang F (b.U ∪ b.V ∪ b.M.sites) u.L W b.M.frame id) :=
    Leaves.eventually_comap .inr (Hang.regular ⟨h.toOff.comap .inr, h.countable, h.wide, h.frame, h.spare⟩ (funext u.range) pd)
  filter_upwards [mem_inf_of_left (reg h), mem_inf_of_left (reg u.hang_bare), mem_inf_of_left (eventually_all.2 coh),
    eventually_all.2 fun s : Finset J => Metric.tendsto_nhds.1 (u.tendsto_star (s.map .inr)) _ (div_pos pd b.M.unit_pos)] with p r₁ r₀ coh near v
  let s := u.scene v
  let X := s.fanOn _ (s.on_D β)
  have w := s.fan.prod_pos univ
  have corner (x t) : (u.L.comap .inr).corner x t = s.fan.corner x t := by rw [Leaves.corner, inf_ite]; congr 2 <;> ext <;> simp
  simp only [corner, univ_unique, sup_singleton, univ_eq_empty, sup_empty] at r₁ r₀
  simp only [inf_map, sup_map, Finset.prod_map] at near
  have le : δ * ∏ j, s.fan.w j ≤ 2 * 2 ^ Fintype.card C * (δ * ∏ j, s.fan.w j) := le_mul_of_one_le_left (by positivity) (by norm_cast; apply Nat.succ_le_of_lt; positivity)
  refine (X.excess_span_le₂ (Regular.le r₁ le) (by positivity) col pη (fun t c => ?_) fun K k _ => ?_).trans (by change _ * ∏ j, s.fan.w j + _ ≤ _ * ∏ j, s.fan.w j; nlinarith)
  · have key := (abs_le.1 (Regular.abs_sub_le (A := s.fan.top s.fan.one) (B := s.fan.bot) (ε := δ * ∏ j, s.fan.w j) r₀
      (fun _ _ l => le_sup_of_le_left (inf_le_inf_left _ (s.fan.corner_mono (s.fan.one_le.trans s.fan.two_le) l))) s.fan.bot_mono (fun t => by
        rw [Fan.top, inf_comm, show s.fan.bot t = _ from bot_sup_eq _]
        exact s.fan.abs_sub_le b.M.unit_pos (fun i n => ⟨s.fan.on_V i, Class.finsetSup _ fun _ m => s.fan.on_tie (ne_of_mem_of_not_mem m n)⟩) (near t)) (subset_refl t))).2
    rw [delta_fan u.off_M .inr (by simp [u.marks]) (by omega), c] at key
    refine (excess_mono₃ le_rfl (sup_le_sup_right (sup_le_sup_right bot_le _) _)).trans ((sub_le_iff_le_add.1 key).trans (by nlinarith))
  by_cases l : k + 1 ≤ Fintype.card {j // col j ∈ K}
  · have := coh K (k + 1) (mem_Icc.2 ⟨by simp, l⟩)
    simp only [Twigs.coh, colouredForest_joint, funext (colouredForest_rel _ _ _ _ _ _ _), inf_empty, sup_empty, inf_top_eq, sup_bot_eq, univ_unique, sup_singleton] at this
    refine (coh_cube ..).trans_le (le_trans (le_of_eq ?_) this)
    refine congrArg₂ (Cube.coh · · (k + 1)) (funext fun t => ?_) (funext fun t => ?_); swap
    · simp [Fan.bot, Fan.comap, X, Scene.fanOn, Scene.factorRelation, Leaves.thinLeafRelation, u.marks, s, scene, Forest.diag, Scene.D, Function.comp_def]
    rw [Fan.top, Flags.corner_eq _ (Flags.two_le _), inf_assoc]; rfl
  refine (excess_eq_zero₂.2 fun x h => mem_of_eq (zero_mem _) (((Cx.mem_only _).1 h.1.2).symm.trans (funext fun t => ?_))).trans_le (mul_nonneg pη (prod_nonneg fun _ _ => (X.pos _).le))
  rw [Cx.degreeProjection_app]; exact ite_eq_right fun e => l (e.ge.trans t.card_le_univ)

end Setup

variable (G J) in
def order : Option (Fin (2 * G.m)) ⊕ J → ℕ := Sum.elim (·.elim (2 * G.m) 1) 0

theorem exists_equations (S : Variety Ω G P) (β : Cell G) (small : β.supp ⊆ S.nhd) : ∀ᶠ v : ℕ in atTop, ∀ t > (0 : ℝ), ∀ α ≤ t • β, ∀ {A B : Frame Ω G P}, A ∈ S.frames → B ∈ S.frames →
    Disjoint A.sites B.sites → A.width = (fun _ => t * v) → B.width = (fun _ => t * v) → S.Fits A α ∧ S.Fits B α ∧ A.D B α ≠ ⊥ := by
  have top := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_all.2 fun a => top.eventually_ge_atTop (S.bound * β.peak a), top.eventually_gt_atTop 0,
    ((tendsto_pow_atTop (n := 2 * G.m) (by have := G.m_pos; omega)).comp top).eventually_gt_atTop (3 ^ (2 * G.m) * β.area)] with v wide pv big t pt α l A B a b d x y
  have fit {A : Frame Ω G P} (a : A ∈ S.frames) (x : A.width = fun _ => t * v) : S.Fits A α :=
    Frames.Fits.mono ⟨a, (Cell.supp_smul_subset ..).trans small, fun i => by simp [x, pt.le]; nlinarith [wide i]⟩ l
  refine ⟨fit a x, fit b y, fun e => ?_⟩
  have key := S.excess_diagonal_le₃ (fit a x) (fit b y) d
  have := A.unit_pos; have := B.unit_pos
  grw [e, excess_bot₂, (On.indep A.on_space B.on_space d).rk_inf, A.rk_space, B.rk_space, G.vol_mono (a := _ + S.bound • α.peak) (b := fun _ => 3 * (t * v))
    (add_nonneg (add_nonneg A.width_pos.le B.width_pos.le) (smul_nonneg S.bound_pos.le α.peak_nonneg)) fun i => by have := (fit a x).wide i; simp [x, y] at this ⊢; linarith,
    x, y, G.vol_const, G.vol_const, l, Cell.area_smul, max_eq_left pt.le] at key
  · simp only [mul_pow] at key; field_simp at key; exact key.not_gt big
  all_goals have := α.area_nonneg; positivity

variable (F) in
set_option maxHeartbeats 400000 in
theorem exists_setup {O : Set G} (o : O ∈ 𝓝 1) : ∃ (δ β : Cell G) (v : ℕ), δ ≠ 0 ∧ δ ≤ β ∧ β.supp ⊆ O ∩ S.nhd ∧ 0 < v ∧ ∀ t > (0 : ℝ), ∀ b : Base F,
    (∀ k, S.Fits (b.M.frame k) (t • β) ∧ ∀ a, S.bound * ((b.ψ k).peak a + 8 * G.m * t) < (b.M.frame k).width a) →
      ∀ {J : Type} [Fintype J] [LinearOrder J] (A : Tuple Ω G P ((Option (Fin (2 * G.m)) ⊕ J) × Fin 2)), (∀ x, A.frame x ∈ F.frames) →
        Disjoint (b.U ∪ b.V ∪ b.M.sites) A.sites → (∀ i k, (A.frame (.inl i, k)).width = fun _ => t * v) → ∀ ε > 0, ∃ u : Setup J b, u.L.frame = A.frame.curry ∧
          (∀ s, u.γ s ≤ t • β ∧ u.γ (s.erase none) = u.γ s) ∧ t • δ ≤ u.γ 𝔽 ∧ ∀ K ≥ 1, (∀ s, b.M.unit * ∏ k, G.vol (widths u.L b.M id s k) < K) →
            ∀ᶠ p in u.general, ∀ v, letI s := u.scene (p := p) v; s.Good ε K ∧ (∀ i, s.M.space ⊓ s.eqs.one (some i) ≤ s.D (t • δ) ⊔ s.B 𝔽) ∧
              s.M.space ⊓ s.eqs.one none ≤ s.D (s.γ univ) ⊔ s.factorRelation (.inl none) := by
  obtain ⟨X, supp, rule⟩ := skoda F (inter_mem o S.nhd_mem)
  replace supp := (Cell.supp_smul_subset (2 * G.m : ℕ) _).trans supp
  have one : 1 ≤ 2 * G.m := by have := G.m_pos; omega
  obtain ⟨v, eqs, wide, pv⟩ := ((exists_equations S _ (supp.trans inf_le_right)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (S.bound * (2 * G.m : ℕ))).and (eventually_gt_atTop 0))).exists
  have scale {a c : ℕ} {ψ φ : Cell G} (l : a ≤ c) (k : ψ ≤ φ) : (a : ℝ) • ψ ≤ (c : ℝ) • φ := (Cell.smul_mono _ k).trans (Cell.smul_le_smul (Nat.cast_le.2 l) _)
  refine ⟨X.lo, _, v, X.ne_zero, by simpa using scale one ((X.lo_le 0).trans (X.γ_le 0)), supp, pv, fun t pt b room J _ _ A ma dis width ε pos => ?_⟩
  let τ : Width := fun _ => t
  have comm (a : ℝ) (ψ : Cell G) : a • τ • ψ = t • a • ψ := Cell.scale_comm ..
  have le (c) : order G J c ≤ 2 * G.m := by rcases c with (_ | _) | _ <;> simp [order, one]
  have total : 2 * ∑ c, order G J c = 8 * G.m := by simp [order]; omega
  have sum (s : Finset _) : ∑ c ∈ s.erase (.inl none), order G J c = #s.toLeft.eraseNone := by
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight, show (s.erase (.inl none)).toLeft = s.toLeft.eraseNone.map .some by ext (_ | _) <;> simp, sum_map]; simp [order]
  have sub := b.T.sites_subset.2 (Fin.forall_fin_two.2 ⟨le_sup_of_le_left b.apart.1, le_sup_of_le_right b.apart.2.1⟩)
  let T := b.M.sum b.T (b.apart.2.2.2.symm.mono_right sub)
  have big (w : Width) := eventually_all.2 fun a => (tendsto_natCast_atTop_atTop.atTop_mul_const pt).eventually_ge_atTop (w a)
  obtain ⟨n, wa, wt, card⟩ := ((eventually_all.2 fun x => big (A.frame x).width).and ((eventually_all.2 fun x => big (T.frame x).width).and
    (eventually_ge_atTop (4 + 4 * Fintype.card (Option (Fin (2 * G.m)) ⊕ J) + 2 * ∑ c, order G J c)))).exists
  have unit {V : Type} [Fintype V] (T : Tuple Ω G P V) : 0 < ∏ v, (T.frame v).unit * G.vol τ := prod_pos fun _ _ => mul_pos (Frame.unit_pos _) (G.vol_pos fun _ => pt)
  obtain ⟨m, r₀, r₁⟩ := ((rule (Option (Fin (2 * G.m)) ⊕ J) n _ (div_pos pos (unit b.M))).and (rule (Option (Fin (2 * G.m)) ⊕ J) n _ (div_pos pos (unit T)))).exists
  let marks : Option (Fin (2 * G.m)) ⊕ J → Finset (Fin 2) := Sum.elim (fun _ => univ) fun _ => {0}
  let L : Leaves Ω G P _ _ := ⟨marks, A.frame.curry, fun c => if order G J c = 0 then (marks c).inf (A.frame ⟨c, ·⟩ |>.space) else
    (A.frame (c, 0)).D (A.frame (c, 1)) ((order G J c : ℝ) • τ • X.α m)⟩
  have hi (s : Finset (Option (Fin (2 * G.m)))) := (comm ..).trans_le (Cell.smul_mono t (scale (s.eraseNone.card_le_univ.trans_eq (Fintype.card_fin _)) (X.γ_le m)))
  have off : L.Off F (b.U ∪ b.V ∪ b.M.sites) := by
    refine ⟨fun _ _ => ma _, fun _ _ => dis.mono_right (A.subset_sites _), A.disjoint, by simp [L, marks], ?_⟩
    rintro (i | j); swap
    · simpa [L, order, marks, Leaves.sites, Leaves.space, F.const_space (ma _), Frame.on_space] using ne_of_apply_ne rk (by simpa using (Frame.rk_pos _).ne')
    have d := A.disjoint (i := (.inl i, 0)) (j := (.inl i, 1)) (by simp)
    obtain ⟨x, y, z⟩ := eqs t pt _ ((comm ..).trans_le (Cell.smul_mono t (scale (le (.inl i)) (X.le_hi m)))) (F.subset (ma _)) (F.subset (ma _)) d (width ..) (width ..)
    rw [show L.range (.inl i) = _ from ite_eq_right (by cases i <;> simp [order, G.m_pos.ne'])]
    exact ⟨F.const_D (ma _) (ma _) d x y, Minors.Modules.on_D (subset_sites (L := L) (mem_univ 0)) (subset_sites (L := L) (mem_univ 1)),
      Finset.le_inf (by simp [L, Fin.forall_fin_two]), z⟩
  let u : Setup J b := ⟨L, fun s => (#s.eraseNone : ℝ) • τ • X.γ m, off, fun k s => (room k).1.mono (hi s), rfl, fun _ => by simp [L, order, Leaves.space]⟩
  have marked {V E : Type} [Fintype V] [Fintype E] {W : Forest G V E} {T mark} (h : Hang F (b.U ∪ b.V ∪ b.M.sites) L W T mark) (ne : mark 0 ≠ mark 1)
      (root : ∀ k, (∀ c, W.tip c ≠ mark k) ∧ T (mark k) = b.M.frame k ∧ W.load (mark k) ≤ (b.ψ k).peak) (w : ∀ v, (T v).width ≤ (n : ℝ) • τ) (c : Fintype.card V ≤ 4) :
      Marked F (b.U ∪ b.V ∪ b.M.sites) L W T mark (order G J) τ (τ • X.α m) n := by
    refine ⟨h, fun _ => pt, ne, fun k => (root k).imp_right fun r a => lt_of_le_of_lt ?_ (r.1 ▸ (room k).2 a), fun _ => rfl, by simp [order, L, marks],
      fun c k => ⟨?_, wa _⟩, w, by omega⟩
    · have := S.bound_pos; grw [total, r.2 a]; simp [τ]
    obtain i | j := c; swap; · simpa [order] using (Frame.width_pos _).le
    intro a; have := S.bound_pos; simp [L, width, τ]; grw [le, ← wide]; exact le_of_eq (by ring)
  let W : Forest G (Fin 2 ⊕ Fin 2) (Fin 2) := ⟨.inl, .inr, b.ψ, Sum.inr_injective, Sum.elim 0 1, by simp⟩
  have load (k) : W.load k = (b.ψ (k.elim id id)).peak := by cases k <;> simp [load_eq, W, -Fin.sum_univ_two]
  have hang : Hang F (b.U ∪ b.V ∪ b.M.sites) L W T.frame .inl := ⟨off, b.countable.union b.M.countable, ⟨⟨Sum.forall.2 ⟨(b.fits · |>.1.mem), (b.fits · |>.2.mem)⟩, T.disjoint⟩,
    fun k => small_of (b.fits k).1.small, by simp only [load]; exact Sum.forall.2 ⟨(b.fits · |>.1.wide), (b.fits · |>.2.wide)⟩⟩,
    Sum.forall.2 ⟨u.hang_bare.frame, fun k => ⟨(b.mem k).2, le_sup_of_le_left ((b.T.subset_sites k).trans sub)⟩⟩,
    fun k a => lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by rw [load]; exact le_add_of_nonneg_right (by positivity)) S.bound_pos.le) ((room k).2 a)⟩
  refine ⟨u, rfl, fun s => ⟨hi s, congrArg (fun s : Finset _ => (#s : ℝ) • _) (by ext; simp)⟩,
    (Cell.smul_mono t (by simpa using scale one (X.lo_le m))).trans (comm ..).ge, fun K k size => ?_⟩
  filter_upwards [mem_inf_of_left (r₀ (.inl none) (marked u.hang_bare zero_ne_one (fun k => ⟨nofun, rfl, fun a => by simp [Forest.load]⟩) (wt <| .inl ·) (by simp))),
    mem_inf_of_left (r₁ (.inl none) (marked hang (by simp) (fun k => ⟨nofun, rfl, (load _).le⟩) wt (by simp))),
    mem_inf_of_left (eventually_cell (eventually_all.2 fun c => eventually_all.2 fun k => (tendsto_thins c k).eventually
      ((S.thin_fits (b.fits k).1.mem).and (S.thin_fits (F.subset (ma (c, k))))))),
    eventually_all.2 fun s => (u.tendsto_star s).eventually_le_const ((lt_div_iff₀' b.M.unit_pos).2 (size s))] with p r₀ r₁ fit size v
  let s := u.scene v
  have top (t) : Frame.joint b.M.frame ⊓ L.corner p.one t ⊓ s.D (u.γ t.toLeft) = s.A t.toLeft ⊓ s.fan.corner s.fan.one t.toRight := by
    rw [(v.corner off _ t).trans (s.corner_eq _ t)]
    exact le_antisymm (fun _ h => ⟨⟨h.1.2.1, h.2⟩, h.1.2.2⟩) fun _ h => ⟨⟨s.D_le _ h.1.2, h.1.1, h.2⟩, h.1.2⟩
  have ties (t : Finset _) : t.sup (L.thinLeafRelation b.M.frame p.cell) = _ := s.sup_tie_eq t
  have weight : L.weight p.cell = _ := s.weight_eq
  obtain ⟨eqs, mono, bare⟩ := r₀
  simp only [id, sum, Function.comp_id, univ_eq_empty, sup_empty, bot_sup_eq, div_mul_cancel₀ _ (unit _).ne', sup_singleton] at eqs mono bare r₁
  refine ⟨⟨pos.le, k, fun c k => F.const_D (b.mem k).1 (ma _) ((off.off c k).mono_left (s.sub_M k)) (fit c k).1 (fit c k).2, fun x y l => ?_,
    bare.congr top ties (by rw [mul_assoc]; exact congrArg _ weight), r₁.2.2.congr (fun t => ?_) (fun t => ?_) (by rw [mul_assoc]; exact congrArg _ weight), fun t => ?_⟩,
    fun i => (eqs _).trans (sup_le_sup (Frame.D_anti _ _ (by rw [comm]; exact Cell.smul_mono t (by simpa [order] using X.lo_le m)))
      (le_sup_of_le (mem_map_of_mem _ (mem_univ i)) le_rfl)), (eqs _).trans (sup_le_sup_right (Frame.D_anti _ _ (scale ((card_le_univ _).trans_eq (Fintype.card_fin _)) le_rfl)) _)⟩
  · have := (top _).ge.trans ((mono _ _ (disjSum_mono l (subset_refl ∅))).trans (sup_le_sup ((top _).trans_le inf_le_left) (ties _).le))
    simp only [toLeft_disjSum, toRight_disjSum, sup_empty, sup_bot_eq, Flags.corner, inf_empty, top_inf_eq, compl_empty] at this
    rw [← excess_eq_zero₂, excess_inf_eq_mul_rank (s.base_A x) (Class.sup _ (s.base_A y) (s.base_B y)) (s.fan.on_inf s.fan.on_one), s.fan.rk_inf_one] at this
    exact excess_eq_zero₂.1 ((mul_eq_zero.1 this).resolve_right (s.fan.prod_pos _).ne')
  · rw [inf_right_comm (s.A _), ← top, show Frame.joint T.frame = _ from Tuple.sum_space ..]; simp only [inf_right_comm _ b.T.space]; rfl
  · rw [sup_right_comm, ← ties, sup_comm]; rfl
  exact ((div_le_iff₀ (mul_pos b.M.unit_pos (s.flags.prod_pos t))).1 (size t)).trans_eq (by rw [← mul_assoc, div_mul_cancel₀ _ b.M.unit_pos.ne'])

end SteinbergForms.Cycle.Split
