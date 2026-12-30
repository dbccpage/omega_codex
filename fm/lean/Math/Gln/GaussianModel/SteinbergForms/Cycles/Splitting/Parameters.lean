import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.GeneralSectionAxioms
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.StarRank

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Leaves
open Flat (widths)
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι J : Type} [MulAction G P] [Fintype ι] [Fintype J] [LinearOrder J] {S : Variety Ω G P}
  [S.Smooth] {F : S.Ground} {ε η K : ℝ} {U V Z : Set Site} {T : Tuple Ω G P (Fin 2)}
set_option linter.unusedSectionVars false

local notation "𝔽" => Finset.map Function.Embedding.some (univ : Finset (Fin (2 * G.m)))

variable (F) in
theorem exists_tuple_in (z : ¬Z.Countable) {w : ι → Width} (p : ∀ i, (w i).Pos) :
    ∃ T : Tuple Ω G P ι, (∀ i, T.frame i ∈ F.frames) ∧ (∀ i, (T.frame i).width = w i) ∧ T.sites ⊆ Z := by
  obtain ⟨T, m, e, -⟩ := F.exists_tuple Set.countable_empty p
  obtain ⟨g, -, l⟩ := exists_perm_into z Set.countable_empty T.countable (by simp)
  exact ⟨T.move g, fun i => F.move_mem (m i) g, e, by simpa using l⟩

variable (S T) in
def Slides (ψ : Fin 2 → Cell G) (χ : Cell G) (O : Set G) (r : ℝ) : Prop := ∀ γ : Cell G, γ.supp ⊆ O → (∀ a, γ.peak a ≤ r) →
  ∀ M : Tuple Ω G P (Fin 2), (∀ k, M.frame k ∈ S.frames ∧ ∀ a, 1 ≤ (M.frame k).width a) → Disjoint T.sites M.sites →
    M.space ⊓ T.space ⊓ (T.frame 1).D (T.frame 0) χ ≤ (M.frame 0).D (M.frame 1) γ ⊓ T.space ⊔ univ.sup fun k => (M.frame k).D (T.frame k) (ψ k)

theorem thin_slides {ψ χ : Cell G} (t : ∀ k, T.frame k ∈ S.frames ∧ ∀ a, 1 ≤ (T.frame k).width a) (inside : ψ.Inside χ) (s : ψ.supp ⊆ S.nhd)
    (peak : ∀ a, 2 * S.bound * ψ.peak a ≤ 1 ∧ S.bound * χ.peak a ≤ 1) : ∀ᶠ φ in G.thin, ∃ O ∈ 𝓝 1, ∃ r > 0, Slides S T ![ψ, φ] χ O r := by
  have pb := S.bound_pos
  obtain ⟨A, ⟨margin, supp, le⟩, a, m⟩ := exists_centre (inside.margin_right.and ((Cell.thin_support S.nhd_mem).and
    (Cell.thin_peak_le (w := fun _ => 1 / (2 * S.bound)) (Width.pos_const.2 (by positivity)))))
  obtain ⟨O, o, mul⟩ := exists_nhds_one_split (inv_mem_nhds_one G ((A.isOpen.preimage (Continuous.prodMk_left a)).mem_nhds m))
  have pos := half_pos (Cell.pos m).least
  filter_upwards [Cell.thin_support (inter_mem o S.nhd_mem), Cell.thin_peak_le (Width.pos_const.2 pos)] with φ sφ pφ
  refine ⟨_, inter_mem o S.nhd_mem, _, pos, fun γ sγ pγ M h d => ?_⟩
  have sum (i) : φ.peak i + γ.peak i ≤ a i := by linarith [show φ.peak i ≤ _ / 2 from pφ i, pγ i, a.least_le i]
  replace le (i) := (le_div_iff₀' (by positivity)).1 (le i)
  have dis (j k) := d.mono (T.subset_sites j) (M.subset_sites k)
  have dt := T.disjoint zero_ne_one; have dm := M.disjoint zero_ne_one
  have first := S.scalars.slide (T := ![T.frame 1, M.frame 0, T.frame 0]) ⟨by simp [Fin.forall_fin_succ, t, h], by simp [Pairwise, Fin.forall_fin_succ, dis, (dis ..).symm, dt, dt.symm]⟩
    (small_of supp) (small_of s) (fun v i => by fin_cases v <;> simp <;> linarith [le i, peak i, (t 0).2 i, (t 1).2 i, (h 0).2 i])
    (fun v _ i => (peak i).2.trans (by fin_cases v <;> simp [t, h])) margin
  have wide (i) := mul_le_mul_of_nonneg_left ((sum i).trans (Cell.le_peak m i)) pb.le
  have second := S.scalars.slide (T := ![M.frame 0, M.frame 1, T.frame 1]) (ψ := A.star)
    ⟨by simp [Fin.forall_fin_succ, t, h], by simp [Pairwise, Fin.forall_fin_succ, dis, (dis ..).symm, dm, dm.symm]⟩ (small_of (sγ.trans inf_le_right))
    (small_of (sφ.trans inf_le_right)) (fun v i => by
      fin_cases v <;> simp <;> linarith [le i, wide i, (h 1).2 i, (t 1).2 i, (h 0).2 i, mul_nonneg pb.le (φ.peak_nonneg i), mul_nonneg pb.le (γ.peak_nonneg i)])
    (fun v _ i => by fin_cases v <;> simp <;> linarith [le i, (h 1).2 i, (t 1).2 i, (h 0).2 i]) fun u v c b x y => by
      simpa using Cell.mem_of_le (ψ := A) (u := (u * v)⁻¹) (mul _ (sφ (Cell.mem_supp x)).1 _ (sγ (Cell.mem_supp y)).1) ((Cell.pos x).add (Cell.pos y).le)
        ((add_le_add (Cell.le_peak x) (Cell.le_peak y)).trans sum)
  simp only [Matrix.cons_val, Frame.D_star] at first second
  have cuts : Minors.Modules.Cuts (Minors.Modules.factors T) T.space := .finsetInf fun k _ => .frame (Minors.Modules.factors T) k
  refine le_trans (le_inf (inf_le_left.trans inf_le_right) fun x m => ?_) (((cuts (.D (.inr (d.symm.mono_left (M.subset_sites 0)))
    (.inr (d.symm.mono_left (M.subset_sites 1))) γ)).2 (.finsetSup fun k _ => .D (.inr (d.symm.mono_left (M.subset_sites k))) (.inl ⟨k, rfl⟩) _)).trans_le
      (sup_le_sup (inf_comm ..).le inf_le_right))
  refine mem_of ((Indep.sup_inf (On.indep (Frame.on_D ..) (Frame.on_space _) ((dis 1 1).union_left dm))
    (On.indep (Frame.on_D ..) (Frame.on_space _) (dm.union_left (dis 0 1)))).le ⟨first ⟨m.2, M.space_le 0 m.1.1⟩, M.space_le 1 m.1.1⟩) ?_
  exact (sup_le_sup second inf_le_left).trans_eq (by simp only [sup_two, Matrix.cons_val]; ac_rfl)

namespace Setup
variable {b : Base F} (u : Setup J b)

instance : u.general.NeBot := by
  refine inf_neBot_iff.2 fun s h t ⟨r, m, l⟩ => ?_
  have small (c) : Tendsto (2 * u.L.jets · c) (thins G _ _) (𝓝 0) := by
    simpa [jets, (u.off.nonempty c).ne_empty] using (tendsto_finsetProd (u.L.marks c) fun k _ =>
      (Cell.tendsto_area_thin.comp (tendsto_thins c k)).const_mul (u.L.frame c k).unit).const_mul 2
  obtain ⟨α, ⟨h, le⟩, m⟩ := (((tendsto_pi.2 fun c => tendsto_pi.2 (Flat.tendsto_stems c)).eventually ((eventually_bind.1 h).and
    (eventually_all.2 fun c => (small c).eventually_le_const ((rk_nonneg _).lt_of_ne' (rk_eq_zero.not.2 (u.off.range c).2.2.2))))).and m).exists
  obtain ⟨_, a, _, b, h⟩ := eventually_prod_iff.1 (eventually_inf_principal.1 (eventually_map.1 h))
  obtain ⟨x, y, a, b, k⟩ := exists_flags F.rich (by simp [Leaves.sites, Frame.countable]) (fun _ _ => u.off.pairwise) (fun c => (u.off.range c).imp_right And.left)
    (fun c => have p : 0 ≤ u.L.jets α c := prod_nonneg fun _ _ => mul_nonneg (Frame.unit_pos _).le (by simp); ⟨p, by linarith, le c⟩) a b
  exact ⟨_, h a b k, l m⟩

theorem family (k) (t : Finset (Fin (2 * G.m))) : S.IsFamily (Option.elim' (b.M.frame k) fun i : t => u.L.frame (.inl (some i)) k) :=
  .cons ⟨fun _ => F.subset (u.off.mem ..), fun _ _ n => u.off.apart (i := (_, _)) (j := (_, _)) (by simpa using n)⟩ (b.fits k).1.mem
    fun _ => (u.off_M.off ..).mono_left (b.M.subset_sites k)

variable (F) in
theorem exists_spans (n : ℕ) : ∃ ρ : ℝ, ∀ {J : Type} [Fintype J] [LinearOrder J] {b : Base F} (u : Setup J b),
    (∀ k a, (n : ℝ)⁻¹ ≤ (b.M.frame k).width a ∧ (b.M.frame k).width a + ∑ i, (u.L.frame (.inl (some i)) k).width a ≤ n) → ∀ ε > 0, ∀ᶠ p in u.general, ∀ v,
      letI s := u.scene (p := p) v; Spans s.M.space (Finset.inf 𝔽 s.eqs.space) (s.B 𝔽) (s.eqs.away 𝔽)ᶜ (ρ * ∏ i ∈ 𝔽, s.eqs.w i) (ε * ∏ i ∈ 𝔽, s.eqs.w i) := by
  obtain ⟨ρ, h⟩ := Split.exists_spans (Fin (2 * G.m)) F n
  refine ⟨ρ * ρ, fun {J _ _ b} u w ε pos => ?_⟩
  obtain ⟨δ, pd, small⟩ : ∃ δ > 0, (2 * ρ + δ) * δ ≤ ε := ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const pos).exists_gt
  filter_upwards [mem_inf_of_left <| eventually_cell <| eventually_all.2 fun k => (tendsto_pi.2 fun i => tendsto_thins (Sum.inl (some i)) k).eventually <|
    h (b.mem k).1 (fun _ => ⟨u.off.mem .., (u.off_M.off ..).mono_left (b.M.subset_sites k)⟩) (fun _ _ n => u.off.apart (i := (_, _)) (j := (_, _)) (by simpa)) (w k) δ pd]
    with p h v R r d
  let s := u.scene v
  have sub (k) := Set.subset_iUnion (s.leaf k · |>.sites)
  have count (k) := (b.M.frame k).countable.union (Set.countable_iUnion (s.leaf k · |>.countable))
  have on (k) := And.intro (On.inl (b.M.frame k).on_space : On (_ ∪ ⋃ i, (s.leaf k i).sites) _) <| And.intro
    (On.inr (Class.finsetInf (s := univ) _ fun i _ => On.mono (Frame.on_space _) (sub k i)) : On ((b.M.frame k).sites ∪ _) _)
    (Class.finsetSup (s := univ) _ fun i _ => On.mono (Frame.on_D .. : On _ (s.stem k i)) (Set.union_subset_union_right _ (sub k i)))
  have far (j c k) := (u.off_M.off c k).mono_left (b.M.subset_sites j)
  have out (k) := Set.disjoint_iUnion_right.2 fun i => d.mono_right ((s.sub_leaf k i).trans
    ((Set.subset_biUnion_of_mem (u := s.eqs.sites) (mem_map_of_mem .some (mem_univ i))).trans (compl_compl _).ge))
  obtain ⟨X, l, o, a, e⟩ := (h 0).mul (h 1) (count 0) (count 1) (by
    simp [s, scene, Scene.leaf, far, (far ..).symm, b.M.disjoint zero_ne_one, fun a b => u.off.apart (i := (a, 0)) (j := (b, 1)) (by simp)])
    le_sup_right le_sup_right (on 0) (on 1) R r ((out 0).union_right (out 1))
  have space : Finset.inf 𝔽 s.eqs.space = _ := (inf_map ..).trans ((inf_congr rfl fun i _ => s.space_inl i).trans inf_inf)
  have jets : ∏ i ∈ 𝔽, s.eqs.w i = Stars.jets (s.leaf 0) (fun i => p.cell (.inl (some i)) 0) * Stars.jets (s.leaf 1) fun i => p.cell (.inl (some i)) 1 := by
    simp only [Finset.prod_map, Stars.jets, ← prod_mul_distrib]; exact prod_congr rfl fun i _ => s.w_inl i
  rw [jets, space, s.B_map, Tuple.space, inf_two]
  exact ⟨X, l, o, a, e.trans (mul_le_mul_of_nonneg_right small (mul_nonneg (Stars.jets_nonneg ..) (Stars.jets_nonneg ..)))⟩

def stars : Tuple Ω G P (Option (Fin (2 * G.m)) × Fin 2) := ⟨fun x => x.1.elim b.M.frame (u.L.frame <| .inl <| some ·) x.2, by
  have far (j c k) := (u.off_M.off c k).mono_left (b.M.subset_sites j)
  rintro ⟨_ | i, k⟩ ⟨_ | j, l⟩ n
  exacts [b.M.disjoint (by simpa using n), far .., (far ..).symm, u.off.apart (i := (_, _)) (j := (_, _)) (by simpa using n)]⟩

theorem stars_eq {p} (v) : letI s := u.scene (p := p) v; letI A := u.stars.frame
    u.stars.space = s.M.space ⊓ Finset.inf 𝔽 s.eqs.space ∧ (univ.sup fun k => univ.sup fun j => (A (none, k)).D (A (some j, k)) (p.cell (.inl (some j)) k)) = s.B 𝔽 ∧
      ∏ k, (A (none, k)).unit * ∏ j, (A (some j, k)).unit * (p.cell (.inl (some j)) k).area = b.M.unit * ∏ i, s.eqs.w (some i) :=
  ⟨by simp only [inf_map, Function.comp_def, Function.Embedding.some_apply, Scene.space_inl]; ext; simp [Tuple.space, stars, scene, Option.forall],
    by rw [sup_two, Scene.B_map]; rfl, by rw [prod_mul_distrib, Finset.prod_comm]; simp only [Scene.w_inl, Fin.prod_univ_two, Tuple.unit]; rfl⟩

theorem stars_off {p} (v) : letI s := u.scene (p := p) v; letI R := b.U ∪ b.V ∪ u.stars.sites; Disjoint R (s.eqs.sites none) ∧ ∀ j, Disjoint R (s.fan.sites j) := by
  let s := u.scene v
  have key (c) (n : ∀ i, .inl (some i) ≠ c) : Disjoint (b.U ∪ b.V ∪ u.stars.sites) (s.flags.sites c) := ((s.far c).mono_left le_sup_left).union_left <|
    Set.disjoint_iUnion_left.2 <| by rintro ⟨_ | i, k⟩; exacts [(s.far c).mono_left (s.sub_M k), .mono_left (s.sub_leaf k i) (s.flags.apart (n i))]
  exact ⟨key (.inl _) nofun, fun j => key (.inr j) nofun⟩

theorem plain {p} (v) : letI s := u.scene (p := p) v; s.eqs.corner s.eqs.one univ ⊓ s.M.space ⊓ (s.D (s.γ univ) ⊔ s.B univ) ≤ s.A univ ⊔ s.B univ := by
  simpa only [Scene.A, Flags.corner, compl_univ, inf_empty, inf_top_eq, inf_map, sup_map] using! (inf_diagonal u.off_M (univ.map .inl) (u.γ univ) p.cell).trans_le
    (sup_le_sup_left inf_le_right _)

end Setup

theorem widths_pos {I : Type} (L : Leaves Ω G P I (Fin 2)) (M s k) : (widths L M id s k).Pos :=
  (Frame.width_pos _).add (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Frame.width_pos _).le)

theorem widths_le {I : Type} [Fintype I] (L : Leaves Ω G P I (Fin 2)) (M : Tuple Ω G P (Fin 2)) (s k a) :
    widths L M id s k a ≤ (M.frame k).width a + ∑ c, (L.frame c k).width a := by
  simp only [widths, Pi.add_apply, Finset.sum_apply, id, filter_eq', add_le_add_iff_left]
  exact le_trans (sum_le_sum fun c _ => by split_ifs <;> simp [(Frame.width_pos _ a).le]) (sum_le_univ_sum_of_nonneg fun _ => (Frame.width_pos _ a).le)

theorem Scene.on_compl_sites_parameters (s : Scene (Fin (2 * G.m)) J F) (β) (t : ι → Finset J) (i) : On (s.eqs.sites i)ᶜ (s.D β ⊔ univ.sup s.fan.one) ∧
    ∀ a, On (s.eqs.sites i)ᶜ (s.M.space ⊓ univ.inf s.fan.two ⊓ (t a).inf (s.D β ⊔ s.fan.tie ·)) :=
  have d := s.valid.off_of s.off (s.on_D β) (.inl i)
  ⟨Class.sup _ d (Class.finsetSup _ fun j _ => On.compl (s.fan.on_one j) (s.flags.apart Sum.inl_ne_inr)), fun _ => Class.inf _ (Class.inf _
    (s.valid.off_of s.off (On.inr s.M.on_space) _) (Class.finsetInf _ fun j _ => On.compl (s.fan.on_two j) (s.flags.apart Sum.inl_ne_inr)))
      (Class.finsetInf _ fun _ _ => Class.sup _ d (s.valid.on_compl_flag_sites_relation_of_ne s.off s.sub_M Sum.inr_ne_inl))⟩

variable (G) in
def copy (m : ℕ) (a : Fin (2 * G.m + 1)) : Fin m ↪ Fin ((2 * G.m + 1) * m) := (Function.Embedding.sectR a _).trans finProdFinEquiv.toEmbedding

theorem filter_copy (m a) : ({j | (finProdFinEquiv.symm j).1 = a} : Finset _) = univ.map (copy G m a) := by
  ext j; obtain ⟨⟨b, i⟩, rfl⟩ := finProdFinEquiv.surjective j; simp [copy, -finProdFinEquiv_symm_apply, eq_comm]

theorem Sends.le {k C W A B W' A'} {B' : Ω.Sub Unit} (h : Sends k U C W A B W' A' B' ε) (l : ε ≤ η) : Sends k U C W A B W' A' B' η :=
  h.imp fun _ ⟨a, b, c, d, e⟩ => ⟨a, b, c.trans l, d.trans l, e.trans l⟩

structure Scene.Fine {m} (s : Scene (Fin (2 * G.m)) (Fin ((2 * G.m + 1) * m)) F) (N : Frame Ω G P) (χ δ : Cell G) (κ K η ε : ℝ) : Prop where
  good : s.Good ε K
  slide : s.M.space ⊓ s.T.space ⊓ (s.T.frame 1).D (s.T.frame 0) χ ≤ s.D (s.γ 𝔽) ⊓ s.T.space ⊔ univ.sup s.factorRelations
  outer (t : Finset _) : exc ((s.M.frame 1).space ⊓ t.inf (s.leaf 1 · |>.space)) (t.sup (s.stem 1)) ≤ K * ∏ i ∈ t, (s.leaf 1 i).unit * (s.p.cell (.inl (some i)) 1).area
  small : κ * s.L.weight s.p.cell ≤ 1
  sends (c) : zone F.const (s.U ∪ s.V ∪ N.sites)ᶜ c → rk c = κ * s.L.weight s.p.cell → Sends F.const (s.U ∪ s.V) (c ⊓ N.space)
    (univ.sup fun a => s.cocycles (univ.map (copy G m a))) (s.factorRelations 0 ⊔ s.mergingKernel δ) (s.factorRelations 1 ⊔ s.mergingKernel δ) (c ⊓ N.space) (N.D (s.T.frame 0) (s.ψ 0))
      (N.D (s.T.frame 1) (s.ψ 1)) (η * rk (c ⊓ N.space))

theorem Scene.Good.le {s : Scene (Fin (2 * G.m)) J F} (g : s.Good ε K) (l : ε ≤ η) : s.Good η K :=
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (s.eqs.prod_pos univ).le) (s.fan.prod_pos univ).le
  { g with pos := g.pos.trans l, bare := g.bare.le k, hung := g.hung.le k }

set_option maxHeartbeats 1000000 in
theorem exists_base {ψ χ O r} {N : Frame Ω G P} {q c : ℕ} (count : (U ∪ V).Countable) (apart : (T.frame 0).sites ⊆ U ∧ (T.frame 1).sites ⊆ V ∧ Disjoint U V)
    (fits : ∀ k, T.frame k ∈ F.frames ∧ S.Fits (T.frame k) (ψ k) ∧ ∀ a, 2 * S.bound * (ψ k).peak a ≤ 1) (o : O ∈ 𝓝 1) (pr : 0 < r) (slides : Slides S T ψ χ O r)
    (n : N ∈ F.frames) (far : Disjoint (U ∪ V) N.sites) (two : 2 ≤ q) (pc : 0 < c) (wide : ∀ a, (q + (2 * G.m + 1) * c + 2 : ℝ) ≤ N.width a)
    (z : ¬Z.Countable) (zone : Disjoint (U ∪ V) Z) (pos : 0 < η) :
    ∃ M h₁ h₂ h₃, ∃ (δ : Cell G) (κ K : ℝ), letI b : Base F := ⟨M, T, ψ, U, V, count, h₁, h₂, h₃⟩; M.sites ⊆ Z ∧
      (∃ w : ℚ, (w : ℝ) ∈ Set.Icc (q - 1 : ℝ) q ∧ ∀ a, (M.frame 0).width a = w) ∧ 0 < κ ∧ ∀ᶠ m : ℕ in atTop, ∀ ε > 0, ∃ u : Setup (Fin ((2 * G.m + 1) * m)) b,
        (∀ x k, (u.L.frame x k).sites ⊆ Z) ∧ (∃ w : ℚ, w ≤ 1 ∧ ∀ x a, (u.L.frame x 0).width a = x.elim (fun _ => w) fun _ => c / m) ∧
          ∀ᶠ p in u.general, ∀ v, (u.scene (p := p) v).Fine N χ δ κ K η ε := by
  have pb := S.bound_pos; have pn := N.rk_pos; have pu := N.unit_pos; have pm := G.m_pos
  have : Nonempty (Fin (2 * G.m)) := ⟨0, by omega⟩
  replace two : (2 : ℝ) ≤ q := mod_cast two
  have fan : 0 ≤ (2 * G.m + 1 : ℝ) * c := by positivity
  obtain ⟨top, hi⟩ := (eventually_all.2 fun a => tendsto_natCast_atTop_atTop.eventually_ge_atTop (N.width a + (2 * G.m + 1) * c)).exists
  have one : (1 : ℝ) ≤ top := by linarith [hi 0, wide 0]
  obtain ⟨B, mb, wb, db⟩ := F.exists_tuple count (w := ![fun _ => q, fun a => N.width a - q])
    (Fin.forall_fin_two.2 ⟨fun _ => by simp only [Matrix.cons_val]; linarith, fun a => by simp only [Matrix.cons_val]; linarith [wide a]⟩)
  have range (k a) : 2 ≤ (B.frame k).width a ∧ (B.frame k).width a + 2 ≤ N.width a := by have := wide a; rw [wb]; fin_cases k <;> constructor <;> dsimp <;> linarith
  have sub := T.sites_subset.2 (Fin.forall_fin_two.2 ⟨le_sup_of_le_left apart.1, le_sup_of_le_right apart.2.1⟩)
  have peak (k a) : (S.bound • (ψ k).peak) a ≤ 1 / 2 := by simp only [Pi.smul_apply, smul_eq_mul]; linarith [(fits k).2.2 a]
  obtain ⟨O', o', r', pr', double⟩ := Cell.eventually_thin.1 <| thin_double (J := Fin (2 * G.m)) (ψ := ψ) (η := η * rk N.space / 4) mb count sub db n far
    (by ext; simp [wb]) (fun k a => by linarith [peak k a, range k a]) (by positivity)
  obtain ⟨δ, β, v, ne, le, supp, pv, setup⟩ := exists_setup F (inter_mem o o')
  obtain ⟨ρ, spans⟩ := Setup.exists_spans F top
  have area := Cell.area_pos.2 ne
  obtain ⟨θ, pθ, budget⟩ : ∃ θ > 0, θ = η * rk N.space * δ.area / N.unit / 6 := ⟨_, by positivity, rfl⟩
  obtain ⟨η₁, p₁, s₁⟩ := exists_pos_mul_lt pθ (ρ * 2 ^ (2 * G.m + 1) * β.area)
  obtain ⟨η₂, p₂, s₂⟩ := exists_pos_mul_lt pθ (2 * G.m + 1)
  obtain ⟨thin, pt, positive⟩ := exists_positive F top (Nat.one_le_cast.1 one) p₁
  have zero (c : ℝ) {r} (p : 0 < r) : ∀ᶠ t in 𝓝[>] 0, t * c < r := nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 0 0 (zero_mul c)).eventually_lt_const p)
  obtain ⟨_, l, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 <| (eventually_drift F (B.frame · |>.width) v.cast_nonneg β p₂).and <| (zero (2 * G.m * v) one_pos).and <|
    (zero v one_pos).and <| (zero (S.bound * 8 * G.m) one_half_pos).and (zero ‖β.peak‖ (r := min (min r r') (min thin 1 / S.bound)) (by positivity))
  obtain ⟨t, lt⟩ := exists_rat_btwn (Set.mem_Ioi.1 l)
  obtain ⟨drift, t₁, t₂, t₃, t₄⟩ := h lt
  replace lt := lt.1; clear h zero l
  replace t₄ (a) := lt_of_le_of_lt (a := ((t : ℝ) • β).peak a) (by simpa only [Cell.peak_smul, max_eq_left lt.le, Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (β.peak.le_norm a) lt.le) t₄
  simp only [lt_min_iff, lt_div_iff₀' pb] at t₄
  replace supp := (Cell.supp_smul_subset t β).trans supp
  replace le := Cell.smul_mono (t : ℝ) le
  have scale (α : Cell G) : ((t : ℝ) • α).area = t ^ (2 * G.m) * α.area := by rw [Cell.area_smul, max_eq_left lt.le]
  replace ne : (t : ℝ) • δ ≠ 0 := Cell.area_pos.1 (by rw [scale]; positivity)
  obtain ⟨M, mm, wm, sm⟩ := exists_tuple_in F (Z := Z \ B.sites) (w := fun k a => (B.frame k).width a - 2 * G.m * (t * v))
    (fun h => z ((h.union B.countable).mono (by simp))) fun k a => by linarith [range k a]
  have lo (k a) : 1 ≤ (M.frame k).width a := by simp only [wm]; linarith [range k a]
  have fit (k) : S.Fits (M.frame k) ((t : ℝ) • β) := ⟨F.subset (mm k), supp.trans inf_le_right, fun a => (t₄ a).2.2.le.trans (lo k a)⟩
  rw [Set.subset_sdiff] at sm
  let b : Base F := ⟨M, T, ψ, U, V, count, ⟨apart.1, apart.2.1, apart.2.2, zone.mono_right sm.1⟩, fun k => ⟨mm k, (fits k).1⟩,
    fun k => ⟨⟨F.subset (mm k), (fits k).2.1.small, fun a => by linarith [peak k a, lo k a]⟩, (fits k).2.1⟩⟩
  have unit := M.unit_pos
  obtain ⟨K, k₁, k₂, k₃⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_gt_atTop (M.unit * ∏ _ : Fin 2, G.vol fun _ => top)).and
    (eventually_gt_atTop (G.vol (fun _ => top) * (M.frame 1).unit)))).exists
  refine ⟨M, b.apart, b.mem, b.fits, (t : ℝ) • δ, M.unit * t ^ (2 * G.m) * δ.area / N.unit, K, sm.1,
    ⟨q - 2 * G.m * (t * v), ⟨by push_cast; linarith, by push_cast; exact sub_le_self _ (by positivity)⟩, by simp [b, wm, wb]⟩, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).eventually_le_const pt] with m p₃ narrow ε' pε'
  obtain ⟨A, ma, wa, sa⟩ := exists_tuple_in F (ι := (Option (Fin (2 * G.m)) ⊕ Fin ((2 * G.m + 1) * m)) × Fin 2) (Z := Z \ (B.sites ∪ M.sites))
    (w := fun x _ => x.1.elim (fun _ => t * v) fun _ => c / m) (fun h => z ((h.union (B.countable.union M.countable)).mono (by simp)))
    (by rintro ⟨_ | _, _⟩ _ <;> dsimp <;> positivity)
  rw [Set.subset_sdiff, Set.disjoint_union_right] at sa
  obtain ⟨ε, pε, small, s₃⟩ : ∃ ε > 0, ε ≤ ε' ∧ (2 ^ ((2 * G.m + 1) * m) + ρ + (2 * G.m + 1) * (2 ^ (2 * G.m + 2) + ((2 * G.m + 1) * m + 1) * 2 ^ ((2 * G.m + 1) * m))) * ε ≤
      θ * (M.unit * t ^ (2 * G.m)) := ((eventually_le_nhds pε').and (((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).eventually_le_const (by positivity))).exists_gt
  obtain ⟨u, frame, cells, inner, good⟩ := setup t lt b (fun k => ⟨fit k, fun a => by simp only [b]; linarith [lo k a, (fits k).2.2 a]⟩) A ma
    ((zone.mono_right sa.1).union_left sa.2.2.symm) (fun _ _ => wa _) ε pε
  have width (x k a) : (u.L.frame x k).width a = x.elim (fun _ => (t * v : ℝ)) fun _ => c / m := by simp [frame, wa]
  have sites (x k) : (u.L.frame x k).sites ⊆ A.sites := frame ▸ A.subset_sites _
  have total {x : ℕ} (l : x ≤ (2 * G.m + 1) * m) : (x * (c / m) : ℝ) ≤ (2 * G.m + 1) * c := by grw [l]; push_cast; field_simp; rfl
  obtain ⟨f, df, lim⟩ := drift .inl u.γ u.off_M (fun k => ⟨fit k, congrFun (wm k)⟩) (by simp [u.marks, width]) cells
  have hang := u.hang (edge ((t : ℝ) • β)) (fun _ => (fit 0).small) fun k a => edge_load .. ▸ (t₄ a).2.2.trans_le (lo k a)
  replace double := double _ ne ((Cell.supp_subset le).trans fun _ h => (supp h).1.2) (fun a => (Cell.peak_mono le a).trans (t₄ a).1.2.le) u.stars
    (by rintro ⟨_ | _, k⟩; exacts [mm k, u.off.mem ..]) (Set.disjoint_iUnion_right.2 <| by
      rintro ⟨_ | _, k⟩
      exacts [((zone.mono_right sm.1).union_left sm.2.symm).mono_right (M.subset_sites k), ((zone.mono_right sa.1).union_left sa.2.1.symm).mono_right (sites ..)])
    fun k => ⟨by ext; simp [Setup.stars, b, wm, width], sup_le (b.fits k).1.wide ((fit k).mono le).wide⟩
  have weight : Tendsto (fun α => M.unit * t ^ (2 * G.m) * δ.area / N.unit * u.L.weight α) (thins G _ _) (𝓝 0) := by
    simpa [weight, jets, (u.off.nonempty _).ne_empty, -Fintype.prod_sum_type] using (tendsto_finsetProd univ fun c _ => tendsto_finsetProd (u.L.marks c) fun k _ =>
      (Cell.tendsto_area_thin.comp (tendsto_thins c k)).const_mul (u.L.frame c k).unit).const_mul (M.unit * t ^ (2 * G.m) * δ.area / N.unit)
  refine ⟨u, fun _ _ => (sites ..).trans sa.1, ⟨t * v, mod_cast t₂.le, by simp [width]⟩, ?_⟩
  filter_upwards [good K k₁ fun s => lt_of_le_of_lt (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun k _ => (G.vol_pos (widths_pos _ _ _ _)).le) fun k _ =>
      G.vol_mono (widths_pos _ _ _ _).le fun a => (widths_le ..).trans (by have := total le_rfl; simp [width, b, wm] at this ⊢; linarith [range k a, hi a])) unit.le) k₂,
    u.drift (K := K) df pε lim, u.span (η := η₁ * ((M.frame 0).unit * (M.frame 1).unit * ((t : ℝ) • β).area)) (finProdFinEquiv.symm · |>.1) (Fintype.card_fin _) hang
      (by have := (M.frame 0).unit_pos; have := (M.frame 1).unit_pos; have := ((t : ℝ) • β).area_nonneg; positivity) pε fun s =>
      positive _ hang (fit 0).small (fun e => ne (Cell.le_zero.1 (e ▸ le))) (t₄ · |>.2.1.le) (fun j => ⟨u.range _, congrFun u.marks _, fun a => (width ..).trans_le narrow⟩) fun a => by
        have := total ((Fintype.card_subtype_le fun j => (finProdFinEquiv.symm j).1 ∈ s).trans_eq (Fintype.card_fin _))
        simp only [width, Function.Embedding.trans_apply, Function.Embedding.inr_apply, Sum.elim_inr, Finset.sum_const, card_univ, nsmul_eq_mul, b, wm, wb, Matrix.cons_val]
        constructor <;> linarith [wide a, hi a, show 0 ≤ 2 * G.m * (t * v : ℝ) by positivity],
    spans u (fun k a => ⟨(inv_le_one_of_one_le₀ one).trans (lo k a), by simp [width, b, wm]; linarith [range k a, hi a]⟩) ε pε,
    mem_inf_of_left <| eventually_cell <| (weight.eventually_le_const one_pos).and <|
      ((tendsto_pi.2 fun i => tendsto_pi.2 (tendsto_thins (Sum.inl (some i)))).eventually double).and <| eventually_all.2 fun s : Finset _ =>
        (tendsto_pi.2 fun i : s => tendsto_thins (Sum.inl (some i.1)) (1 : Fin 2)).eventually <| thin_star (u.family 1 s) <| lt_of_le_of_lt
          (G.vol_mono ((Frame.width_pos _).add (sum_nonneg fun _ _ => (Frame.width_pos _).le)).le fun a => by
            simp [width, b, wm]; grw [s.card_le_univ]; simp; linarith [range 1 a, hi a]) ((lt_div_iff₀ (Frame.unit_pos _)).2 k₃),
    mem_inf_of_left (eventually_valid B.countable)] with p good drift span spans ⟨light, double, outer⟩ fresh valid
  obtain ⟨g, eqs, last⟩ := good valid
  let s := u.scene valid
  refine ⟨g.le small, slides _ ((Cell.supp_subset (cells _).1).trans fun _ h => (supp h).1.1) (fun a => (Cell.peak_mono (cells _).1 a).trans (t₄ a).1.1.le) M
    (fun k => ⟨F.subset (mm k), lo k⟩) (zone.mono sub sm.1), fun x => ?_, light, fun C zc rc => ?_⟩
  · simpa only [Stars.spaces, Stars.starRelations, Stars.jets, univ_eq_attach, ← mul_assoc, div_mul_cancel₀ _ (Frame.unit_pos _).ne', b, ← inf_attach x, ← sup_attach x,
      ← prod_attach x] using! outer x
  have cover := Scene.excess_top_inf_le (s := s) (Y := s.mergingKernel ((t : ℝ) • δ) ⊔ univ.sup fun a => s.cocycles (univ.map (copy G m a))) (s.on_compl_sites_parameters _ _)
    (le_sup_of_le_left <| le_sup_of_le_left <| sup_le (le_sup_of_le_left le_sup_right) (sup_le_sup_right (le_sup_of_le_left (Frame.D_anti _ _ le)) _))
    (spans valid) le_rfl (span valid) fun a => le_trans (excess_mono₃ le_rfl (sup_le_sup (le_sup_of_le_left (sup_le_sup_right
      (le_sup_of_le_left (inf_le_right.trans (Frame.D_anti _ _ inner))) _)) (le_sup_of_le (mem_univ a) (congrArg s.cocycles (filter_copy m a)).le)))
        (g.fitting last (u.plain valid) (drift valid g) (cells _).1 _)
  have pw : 0 < s.L.weight s.p.cell := s.flags.prod_pos univ
  obtain ⟨space, ties, jets⟩ := u.stars_eq valid
  have out (x) (h : Disjoint (U ∪ V ∪ u.stars.sites) (s.flags.sites x)) : Disjoint (U ∪ V ∪ B.sites ∪ u.stars.sites) (s.flags.sites x) :=
    Set.union_right_comm .. ▸ h.union_left ((sa.2.1.symm.mono_right (Set.iUnion₂_subset fun _ _ => sites ..)).union_right (fresh.off x))
  refine (Scene.sends (s := s) (W' := C ⊓ N.space) (H := fun k => N.D (T.frame k) (ψ k)) (η := η * rk N.space / 4 * rk C) count eqs cover
    ((count.union B.countable).union u.stars.countable) ((u.stars_off valid).imp (out (.inl _)) fun h j => out (.inr j) (h j)) fun a za ra => ?_).le ?_
  · rw [← space, ← ties]
    exact double a C za zc (by rw [rc]; positivity) (by rw [jets, rc, ra, scale, Scene.weight_eq, Fintype.prod_option]; simp only [s, b]; field_simp)
  rw [(On.indep_compl (On.inr N.on_space) zc.2).symm.rk_inf, rc, ← Fin.prod_univ_two (M.frame · |>.unit), ← Tuple.unit, scale]
  have p := mul_pos unit (pow_pos lt (2 * G.m))
  simp only [Fintype.card_fin]; push_cast
  linear_combination s.L.weight s.p.cell * ((s₁.le + s₂.le + 3 * budget) * (M.unit * t ^ (2 * G.m)) + s₃)

end SteinbergForms.Cycle.Split
