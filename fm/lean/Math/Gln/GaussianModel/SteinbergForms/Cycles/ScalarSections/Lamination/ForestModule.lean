import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.CoxSections
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.DegreeShift
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.NegativeTwist
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.ForestRank
import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.EdgeSliding

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology Function Finset
open SteinbergRankThree (AdicField Bop)
open Graphs (back edges)

variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (S : Variety K 𝔾 Lam.Point) (R : Minors.Roots K V) (g : V → 𝔾) (F : Forest 𝔾 V E) {v w : V → Width}

structure IsLam : Prop where
  frames : S.frames = Lam.frames K
  pure : S.NoTorsion
  sparse {ψ} : S.Small ψ → ∀ {V : Type} (g : V → 𝔾) a b, Lam.Sparse (reach ⊔ Lam.graphSpread) (back g a b ψ).supp
  bound : Lam.rate * (cost ⊔ Lam.unitThicknessEdgeWidthCost : ℕ) < S.bound
  cost_le : cost ≤ S.bound

abbrev cells (e : E) : Cell 𝔾 := back g (F.src e) (F.tip e) (F.cell e)

def mod : Mod K R.pi.Fun (V → Width) := ⟨coxTopSubspace R, fun _ => null R (edges F) (cells g F), {w | ∀ a, (w a).Pos ∧ S.bound • F.load a ≤ w a}⟩

variable {S R g F}

theorem nonneg_of_dom (m : w ∈ (mod S R g F).dom) : 0 ≤ w := fun a => (m a).1.le

theorem upper_dom : IsUpperSet (mod S R g F).dom := fun _ _ l m a => ⟨fun j => ((m a).1 j).trans_le (l a j), (m a).2.trans (l a)⟩

theorem dom_mono {E'} [Fintype E'] {F' : Forest 𝔾 V E'} (l : ∀ a, F'.load a ≤ F.load a) (m : w ∈ (mod S R g F).dom) : w ∈ (mod S R g F').dom :=
  fun a => ⟨(m a).1, (smul_le_smul_of_nonneg_left (l a) S.bound_pos.le).trans (m a).2⟩

omit [Fintype E] in
theorem null_mono {E'} {F' : Forest 𝔾 V E'} (f : E' → E) (h : ∀ e, F.src (f e) = F'.src e ∧ F.tip (f e) = F'.tip e ∧ F.cell (f e) ≤ F'.cell e) :
    null R (edges F') (cells g F') ≤ null R (edges F) (cells g F) := fun s m => by
  simp only [null, Lam.jointKer, Submodule.mem_iInf, Submodule.mem_comap] at m ⊢
  refine fun δ t Z z l => (iSup_le fun e => le_iSup_of_le (f e) (by simp [edges, h e]) : (_ : R.pi.Sub) ≤ _) (m (δ ∘ f) (t ∘ f) Z z fun x i e => ?_)
  exact Graphs.back_mono (h e).2.2 (by simpa [cells, edges, h e] using l x i (f e))

omit [Fintype E] in
theorem null_le_null_update_cell [DecidableEq E] {e ψ} (l : ψ ≤ F.cell e) : null R (edges F) (cells g F) ≤ null R (edges (F.put e ψ)) (cells g (F.put e ψ)) :=
  null_mono (F := F.put e ψ) id fun f => ⟨rfl, rfl, F.cell_update_le l f⟩

theorem isMod : (cox R).IsMod (mod S R g F) :=
  ⟨cox_acts_scalarSections, fun _ f _ _ _ => times_mem_null (isTimes f) (by simp [F.edge_source_ne_target]), fun _ => (Graphs.isForest_edges F).full_jointKer .., dim_scalarSections_ne_top, act_one⟩

namespace IsLam

variable (h : IsLam S) (small : ∀ e, S.Small (F.cell e))
include h

omit [Fintype V] in
theorem lt {a} (m : (w a).Pos ∧ S.bound • F.load a ≤ w a) {c : ℕ} (l : c ≤ cost ⊔ Lam.unitThicknessEdgeWidthCost) (j) :
    c * ∑ k, (edges F k).deg a * (cells g F k).peak j < (Lam.rate⁻¹ • w) a j := by
  have e : ∑ k, (edges F k).deg a * (cells g F k).peak j = F.load a j := by
    simp [F.load_eq, Lam.Edge.deg, add_mul, Pi.single_apply, ite_apply, eq_comm]
  rw [e]; refine (lt_inv_mul_iff₀ Lam.rate_pos).2 ?_
  obtain z | p := (F.load_nonneg a j).eq_or_lt
  · simpa [← z] using m.1 j
  rw [← mul_assoc]
  exact (mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 l) Lam.rate_pos.le).trans_lt h.bound) p).trans_le (m.2 j)

omit [DecidableEq V] in
theorem family (T : Lam.DisjointFramings K V) (g : V → 𝔾) : S.IsFamily fun v => (T v).frame.translate (g v) := ⟨fun _ => h.frames ▸ ⟨_, _, rfl⟩, T.disjoint⟩

include small

theorem wide (m : w ∈ (mod S R g F).dom) : Wide (edges F) (cells g F) (Lam.rate⁻¹ • w) :=
  ⟨Graphs.isForest_edges F, fun _ => ⟨_, rfl⟩, fun e => (h.sparse (small e) _ _ _).mono le_sup_left le_rfl, fun a => h.lt (m a) le_sup_left⟩

theorem sub_null (T : Lam.DisjointFramings K V) (l : ∀ a, S.bound • F.load a ≤ Lam.rate • (T a).w) :
    T.source.sub (Lam.jointKer T.label.toCuts (edges F) fun k => SetLike.coe (cells g F k)) =
      T.source.space ⊓ F.forestDiagonalSum (fun v => (T v).frame.translate (g v)) univ := by
  have f : T.Fits (edges F) (cells g F) := T.fits_of_sparse (Graphs.isForest_edges F) (fun e => (h.sparse (small e) _ _ _).mono le_sup_right le_rfl)
    fun a j => (h.lt (w := fun a => Lam.rate • (T a).w) ⟨(T a).pos.smul Lam.rate_pos, l a⟩ le_sup_right j).trans_eq (by simp [Lam.rate_pos.ne'])
  have e := Minors.Stars.spaces_inf_sup (h.family T g).sites F.src F.tip F.cell univ univ
  simp only [← Frame.joint.eq_1, Graphs.joint_eq, ← Graphs.ofEdge_back T g (F.edge_source_ne_target _)] at e
  refine .trans (f.sub_jointKer_le.antisymm (iSup_le fun k => T.source.sub_mono fun s m => ?_)) (e.trans (sup_univ_eq_iSup _)).symm
  simp only [Lam.jointKer, Submodule.mem_iInf, Submodule.mem_comap]
  exact fun δ t Z z l => Submodule.mem_iSup_of_mem k (Lam.Edge.mem_ker.1 m _ _ Z z fun x i => l x i k)

theorem good : (cox R).Good (mod S R g F) := ⟨isMod, upper_dom, fun {l v w q} net m k => by
  have d (c) := (cox R).net net _ (Submodule.subset_span ⟨c, rfl⟩)
  have cube {A} (a : (cox R).Acts A) : IsCube (fun c => (cox R).act (q c)) fun s => A (w + ∑ _ ∈ s, v) :=
    ⟨fun _ _ => (Commute.all ..).map _, (a.stable (x := fun c _ => q c) (fun c _ => d c) w).mem 0⟩
  have p := (cox R).nonneg ((cox R).net net 0 (zero_mem _))
  obtain ⟨n, u, pos, e, net⟩ := net
  have eq (s : Finset (Fin l)) : (mod S R g F).A (w + ∑ _ ∈ s, v) = sec R (Lam.rate⁻¹ • w + #s • fun a j => n a j * u) := by
    rw [← e, smul_comm, ← smul_add, sum_const]; exact scalarSections_eq_sec_of_nonneg (add_nonneg (nonneg_of_dom m) (nsmul_nonneg p _))
  rw [← multiCubeCohomologyDim_one (cube isMod.top) (cube isMod.bot)]
  refine Almost.of_eventually fun f ⟨a, z⟩ => (koszul R _ _ _ (h.wide small m) pos net (fun s => if #s = k then f s else 0)
    (fun s => by split; exacts [(eq s).le (a s trivial), zero_mem _]) fun s => ?_).mono fun c ⟨x, b⟩ =>
      mem_sup_map.2 ⟨x, fun s _ => (eq s).ge (b s).1, fun s e => by simpa only [e.out, ite_true] using! (b s).2⟩
  by_cases c : #s = k + 1
  · convert! z s c using 1
    exact sum_congr rfl fun i m => by have := card_erase_add_one m; simp only [ite_eq_left (by omega : #(s.erase i) = k)]; rfl
  · exact kos_mem fun i m => by have := card_erase_add_one m; simp [show ¬#(s.erase i) = k by omega]⟩

omit small in
theorem exists_sizes (p : ∀ a, (w a).Pos) : ∃ T, S.IsFamily T ∧ (fun a => (T a).width) = w ∧ ∀ {E : Type} [Fintype E] (F : Forest 𝔾 V E),
    (∀ e, S.Small (F.cell e)) → w ∈ (mod S R g F).dom →
      (mod S R g F).size w = (∏ a, Lam.cellUnit (R.label a).toCuts) / (∏ a, (T a).unit) * exc (Frame.joint T) (F.forestDiagonalSum T univ) := by
  obtain ⟨T, e, d⟩ := exists_framings R (Lam.rate⁻¹ • w) fun a => (p a).smul (inv_pos.2 Lam.rate_pos)
  replace e (a) : Lam.rate • (T a).w = w a := by simp [e, Lam.rate_pos.ne']
  refine ⟨_, h.family T g, funext e, fun F small m => ?_⟩
  have d := d _ (cells g F) (Graphs.isForest_edges F)
  rw [h.sub_null small T fun a => (m a).2.trans (e a).ge, excess_eq_rank_sub_rank_inf₂, inf_left_idem, ← excess_eq_rank_sub_rank_inf₂] at d
  rw [← scalarSections_eq_sec_of_nonneg (nonneg_of_dom m)] at d
  refine (congrArg _ d).trans ?_
  rw [Graphs.joint_eq, ENNReal.toReal_ofReal (mul_nonneg (prod_nonneg fun _ _ => (div_pos (Lam.cellUnit_pos _) (Lam.cellUnit_pos _)).le) (exc_nonneg ..)), prod_div_distrib]; rfl

theorem exists_size (m : w ∈ (mod S R g F).dom) : ∃ T, F.Wide S.toFrames T ∧ (fun a => (T a).width) = w ∧
    (mod S R g F).size w = (∏ a, Lam.cellUnit (R.label a).toCuts) / (∏ a, (T a).unit) * exc (Frame.joint T) (F.forestDiagonalSum T univ) :=
  (h.exists_sizes (m · |>.1)).imp fun _ ⟨f, e, s⟩ => ⟨⟨f, small, fun a => (m a).2.trans (e.ge a)⟩, e, s F small m⟩

theorem tendsto_layer [DecidableEq E] (m : w ∈ (mod S R g F).dom) (e) : Tendsto (fun δ => quot ((mod S R g F).A w ⊓
    (mod S R g (F.put e ((F.cell e).lower δ))).B w) ((mod S R g F).B w)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨T, -, -, size⟩ := h.exists_sizes (R := R) (g := g) (m · |>.1)
  have t := ENNReal.tendsto_ofReal (((F.tendsto_excess_diagonalSum T e (Frame.joint T) univ).const_mul
    ((∏ a, Lam.cellUnit (R.label a).toCuts) / ∏ a, (T a).unit)).const_sub ((mod S R g F).size w))
  rw [← size F small m, sub_self, ENNReal.ofReal_zero] at t
  refine (t.mono_left nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono fun δ p => ?_)
  have l := (F.cell e).lower_le_self δ
  beta_reduce
  rw [← size (F.put e ((F.cell e).lower δ)) (fun f => (small f).mono (F.cell_update_le l f)) (dom_mono (F.vertexWeight_update_le l) m)]
  exact (isMod (F := F)).layer (mod S R g (F.put e _)) rfl (null_le_null_update_cell l)

theorem exists_lifts [DecidableEq E] (m : w ∈ (mod S R g F).dom) {e} (leaf : ∀ f, F.src f ≠ F.tip e) {κ} (p : 0 < κ) : ∃ u P, (cox R).Free P u ∧
    (∀ a j, u a j ≤ if a = F.src e ∨ a = F.tip e then S.bound * w (F.tip e) j else κ) ∧ ∀ δ > 0, ∀ a ∈ P, (cox R).Lifts (mod S R g F)
      (mod S R g (F.put e ((F.cell e).lower δ))).B (mod S R g (F.sub (· ≠ e))).B (fun v f => IsScalar (Lam.rate⁻¹ • v) f.1 ∧ v (F.tip e) = 0)
        {v | w ≤ v ∧ v (F.tip e) = w (F.tip e)} u a := by
  have r := Lam.rate_pos
  obtain ⟨n, u, l, q, u₀, net, size, lift⟩ := exists_lift R _ _ _ (h.wide small m) (k := e) rfl (by simpa) (div_pos p r)
  have f := Cox.free_net (C := cox R) (v := Lam.rate • fun a j => n a j * u) (q := fun c => ⟨_, (net.power c).1.1⟩) ⟨n, u, u₀, inv_smul_smul₀ r.ne' _, net⟩
  refine ⟨_, _, f, fun a j => (mul_le_mul_of_nonneg_left (size a j) r.le).trans ?_, fun δ δ₀ => Cox.lifts_span isMod.top isMod.bot isMod.bot <|
    Set.forall_mem_range.2 fun c => ?_⟩
  · split
    exacts [le_trans (by simp [mul_left_comm Lam.rate, r.ne']) (mul_le_mul_of_nonneg_right h.cost_le ((m _).1 j).le), (mul_div_cancel₀ _ r.ne').le]
  obtain ⟨Φ, k⟩ := lift c δ δ₀
  refine ⟨fun w => Φ _ ∘ₗ Submodule.inclusion (scalarSections_le_sec_smul w), fun v ⟨le, eq⟩ s => ?_⟩
  obtain ⟨a, b, z, t⟩ := k (Lam.rate⁻¹ • v) (smul_le_smul_of_nonneg_left le (inv_pos.2 r).le) (by simp [eq]) ⟨s, scalarSections_le_sec_smul v s.2⟩
  refine ⟨(scalarSections_eq_sec_of_nonneg (add_nonneg ((nonneg_of_dom m).trans le) f.nonneg)).ge (by rwa [smul_add, inv_smul_smul₀ r.ne']), ?_, z, ?_⟩
  · simp only [mod, null, Lam.jointKer, Submodule.mem_iInf, Submodule.mem_comap]
    refine fun _ _ Z z l => Submodule.mem_iSup_of_mem e (Lam.Edge.mem_ker.1 b _ _ Z z fun x i => ?_)
    have : cells g (F.put e ((F.cell e).lower δ)) e = (cells g F e).lower δ := by simp only [cells, update_self]; rw [back, Cell.translate_lower, Cell.about_lower, back]
    exact this.le (l x i e)
  rintro d f _ y o rfl eq
  have same {a b} (e : a = b) (x : sec R a) : Φ a x = Φ b ⟨x, e ▸ x.2⟩ := by subst e; rfl
  exact (same (smul_add ..) _).trans (t _ f.1 _ o.1 (by simp [o.2]) eq)

theorem moves_edge {e a b} (ends : edges F e = ⟨.inl a, b⟩ ∨ edges F e = ⟨.inl b, a⟩) {t ε : Width} (p : 0 ≤ t) (q : ε.Pos) (m : v ∈ (mod S R g F).dom)
    (n : w ∈ (mod S R g F).dom) (eq : w + Pi.single a t = v + Pi.single b (t + ε)) : (cox R).Moves (mod S R g F) v w := by
  have r := inv_pos.2 Lam.rate_pos
  obtain ⟨M, acts, k⟩ := exists_move R _ (cells g F) ends (smul_nonneg r.le p) (q.smul r)
  have G := h.good (R := R) (g := g) small
  replace k {d} (l : 0 ≤ d) := k _ _ (h.wide small (G.add_mem m l)) (h.wide small (G.add_mem n l)) (by
    simp only [← smul_add, Pi.single_smul]; rw [add_right_comm, eq, add_right_comm])
  exact ⟨fun d => M ⊓ (coxTopSubspace R (v + d)).prod (coxTopSubspace R (w + d)), And.right, fun {_ f _ _} d x => ⟨acts _ (isTimes f) _ x.1, 
    add_assoc v .. ▸ cox_acts_scalarSections d x.2.1, add_assoc w .. ▸ cox_acts_scalarSections d x.2.2⟩,
    fun l x => (k l _ (scalarSections_le_sec_smul _ x)).1.mono fun c ⟨t, y, z⟩ => ⟨t, z, Submodule.smul_mem _ _ x, (scalarSections_eq_sec_of_nonneg (nonneg_of_dom (G.add_mem n l))).ge y⟩,
    fun l x => (k l _ (scalarSections_le_sec_smul _ x.2.1)).2 _ (scalarSections_le_sec_smul _ x.2.2) x.1⟩

theorem moves {o} (L : Finset V) (star : ∀ a ∈ L, ∃ e, F.src e = o ∧ F.tip e = a) (m : v ∈ (mod S R g F).dom) (n : w ∈ (mod S R g F).dom)
    (sum : v o + ∑ a ∈ L, v a = w o + ∑ a ∈ L, w a) {z : V → Width} (out : ∀ a ∉ insert o L, v a = w a ∧ z a = 0) (pos : ∀ a ∈ insert o L, (z a).Pos) :
    (cox R).Moves (mod S R g F) v (w + z) := by
  have f {L : Finset V} {z : V → Width} (out : ∀ a ∉ L, z a = 0) (pos : ∀ a ∈ L, (z a).Pos) := free (R := R) fun a => (em' _).imp (out a) (pos a)
  induction L using Finset.induction generalizing v w z with
  | empty =>
    obtain rfl : v = w := funext fun a => by by_cases e : a = o <;> simp_all
    obtain ⟨a, r⟩ := (f (out · · |>.2) pos).reg (h.good (g := g) small)
    exact r.moves (h.good small) m
  | insert a L no ih =>
    obtain ⟨e, rfl, rfl⟩ := star a (by simp)
    have ne := F.edge_source_ne_target e
    have off {b} (k : b ∈ L) : b ≠ F.src e ∧ b ≠ F.tip e := by obtain ⟨f, p, q⟩ := star b (by simp [k]); exact ⟨p ▸ q ▸ (F.edge_source_ne_target f).symm, ne_of_mem_of_not_mem k no⟩
    let t := v (F.tip e) ⊓ w (F.tip e)
    let ε := (2⁻¹ : ℝ) • z (F.src e)
    have ε₀ : ε.Pos := (pos _ (by simp)).smul (by simp)
    let φ (u : V → Width) := update (update u (F.tip e) t) (F.src e) (u (F.src e) + (u (F.tip e) - t + ε))
    have dom {u} (k : u ∈ (mod S R g F).dom) (l : t ≤ u (F.tip e)) : φ u ∈ (mod S R g F).dom := upper_dom (a := update u (F.tip e) t)
      (le_update_self_iff.2 (by simpa [ne] using add_nonneg (sub_nonneg.2 l) ε₀.le)) fun b => by
        obtain rfl | c := eq_or_ne b (F.tip e)
        exacts [by rw [update_self]; exact ⟨fun j => lt_min ((m _).1 j) ((n _).1 j), le_inf (m _).2 (n _).2⟩, by simpa [c] using k b]
    let y := update (update z (F.tip e) 0) (F.src e) ε
    have y₀ (b) (k : b ∉ insert (F.src e) L) : φ v b = φ w b ∧ y b = 0 := by have := out b; simp only [φ, y]; clear * - this k; grind
    have y₁ (b) (k : b ∈ insert (F.src e) L) : (y b).Pos := by have := pos b; simp only [y]; clear * - this k ε₀ no; grind
    refine ((h.moves_edge small (e := e) (.inr rfl) (sub_nonneg.2 (inf_le_left : t ≤ _)) ε₀ m (dom m inf_le_left) ?_).trans
      (ih (fun a m => star a (mem_insert_of_mem m)) (dom m inf_le_left) (dom n inf_le_right) ?_ y₀ y₁)).trans (h.moves_edge small (e := e) (.inl rfl) (sub_nonneg.2 (inf_le_right : t ≤ _))
        (pos (F.tip e) (by simp)) ((h.good small).add_mem (dom n inf_le_right) (f (y₀ · · |>.2) y₁).nonneg)
          ((h.good small).add_mem n (f (out · · |>.2) pos).nonneg) ?_)
    on_goal 2 => simp only [sum_insert no] at sum; simp +contextual only [φ, update_self, update_of_ne, off, ne_eq, not_false_eq_true]; linear_combination sum
    all_goals ext b j; by_cases p : b = F.src e <;> by_cases q : b = F.tip e <;>
      first | exact (ne (p.symm.trans q)).elim | (simp [φ, y, ε, t, p, q, ne, ne.symm] <;> ring)

end IsLam

end SteinbergForms.Scalar
