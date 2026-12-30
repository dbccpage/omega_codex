import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.RanksOnThinStars
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.UltraproductRanks
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.TranslationAction
noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Stars
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι I J E : Type} [MulAction G P] [Fintype ι] [Fintype I] [Fintype J] [Fintype E]
  {S : Variety Ω G P} {R : Set Site} {U : Tuple Ω G P ι} {η : ℝ} {T M : Frame Ω G P} {ψ : Cell G}

namespace StarFamily
theorem thin_chains [S.Smooth] (B : StarFamily ι J S) (s : Finset J) {Λ : Type*} {l : Filter Λ} {α : Λ → J → ι → Cell G} (thin : ∀ j i, Tendsto (α · j i) l G.thin)
    (c : R.Countable) (off : ∀ j, Disjoint R (B.T j).sites) {v : E → Option J} (u : Fresh S R U (B.width s)) {p : I → Probe ι E R S} (b : ∀ a, B.Bears s v (p a))
    {A : Ω.Sub (I × Unit)} (a : On R A) (pos : 0 < η) : ∀ᶠ x in l, ∀ N : I → Ω.Sub Unit, (∀ a, On R (N a)) →
    dist (exc (A ⊓ (B.top s).pow _) (.pi fun a => (p a).rel (N a) (B.T <| v ·) ⊔ B.starDiagonals s (α x)) / B.unit s (α x))
      (exc (A ⊓ U.space.pow _) (.pi fun a => (p a).rel (N a) fun _ => U) / U.unit) < η := by
  classical
  obtain ⟨H, d, room⟩ := B.exists_rooms c off
  let V (i) := G.vol (B.width s i)
  have V0 (i) : 0 < V i := G.vol_pos (u.width i ▸ Frame.width_pos _)
  let δ (ε : ℝ) := ∑ e : E × ι, ε * ∏ j ∈ univ.erase e.2, ((1 + ε) * V j)
  let err (ε : ℝ) := Fintype.card I * (δ ε + (∏ i, V i - ∏ i, (V i - ε))) + rk A * (∏ i, ((1 + ε) * V i) - ∏ i, (V i - ε))
  have hi : Tendsto err (𝓝 0) (𝓝 0) := Continuous.tendsto' (by unfold err δ; fun_prop) _ _ (by simp [err, δ])
  obtain ⟨ε, e0, e1, hi⟩ := ((eventually_all.2 fun i => eventually_le_nhds (V0 i)).and (hi.eventually_lt_const pos)).exists_gt
  have sub (a e i) := (Tuple.subset_sites _ i).trans ((p a).sites e)
  filter_upwards [B.thin_pos s thin, eventually_all.2 (B.thin_star s · thin), eventually_all.2 (B.eventually_exc_topAt_le s · thin e0),
    eventually_all.2 fun i => B.thin_frame s i thin c (room i) (v := fun e : I × E => v e.2)
      (fun e => ⟨⟨(p e.1).fits e.2 i, sub _ _ _⟩, (b e.1 e.2).1 i, (b e.1 e.2).2⟩) e0] with x u0 star size h N n
  set r := exc (A ⊓ U.space.pow _) (.pi fun a => (p a).rel (N a) fun _ => U) / U.unit
  have r0 : 0 ≤ r := div_nonneg (exc_nonneg ..) U.unit_pos.le
  choose W sites h using h
  have le (i) := (h i).le
  have unit (i) : (W i).unit = B.unitAt s (α x) i := (h i).unit
  replace star (i) := (star i).1.le
  let W' : Tuple Ω G P ι := ⟨W, fun i j n => (d n).mono (sites i) (sites j)⟩
  have o (i) := B.on_at s (α x) i (room i).subset
  have far (i) := (room i).off
  have copy := excess_pow_div_unit_eq (V := W') (areCopies c u.off (Set.disjoint_iUnion_right.2 fun i => (far i).mono_right (sites i))
    fun i => ⟨u.mem i, (h i).mem, (h i).width.trans (u.width i).symm⟩) (.const a) (.pi fun a => (p a).same (n a) U W')
  have rank (i) : rk (W i).space = V i * B.unitAt s (α x) i := by rw [Frame.rk_space, (h i).width, unit, mul_comm]; rfl
  have edge {i} {X Y} (a : On (H i ∪ R) X) (b : On (H i ∪ R) Y) (h : exc (B.topAt s i ⊓ X) (Y ⊔ B.starRelationsAt s (α x) i) ≤ ε * B.unitAt s (α x) i) :
      exc (B.top s ⊓ X) (Y ⊔ B.starDiagonals s (α x)) ≤ (ε * ∏ j ∈ univ.erase i, ((1 + ε) * V j)) * B.unit s (α x) := by
    rw [top_eq, ties_eq_sup_starRelationsAt, excess_one_factor d far o a b, StarFamily.unit, ← mul_prod_erase _ _ (mem_univ i), mul_mul_mul_comm, ← prod_mul_distrib]
    exact mul_le_mul h (prod_le_prod₀ (fun _ _ => exc_nonneg ..) fun j _ => size j) (prod_nonneg fun _ _ => exc_nonneg ..) (mul_nonneg e0.le (star i))
  have onT (a e i) := on_D (ψ := (p a).ψ e i) (((B.subset_sitesAt i (v e)).trans (room i).subset).trans Set.subset_union_left) ((sub a e i).trans Set.subset_union_right)
  have onW (a e i) := on_D (ψ := (p a).ψ e i) ((sites i).trans Set.subset_union_left) ((sub a e i).trans Set.subset_union_right)
  have plain {t : ι → Ω.Sub Unit} (o : ∀ i, On (H i) (t i)) (l : ∀ i, (W i).space ≤ t i) (a) (e : E × ι) :
      Plain ⟨t, H, o, d⟩ ((W e.2).D (((p a).Z e.1).frame e.2) ((p a).ψ e.1 e.2)) := .of fun i => (eq_or_ne e.2 i).imp
    (fun h : e.2 = i => h ▸ (Frame.D_le_left ..).trans (l _)) fun n => On.mono (onW ..) ((d n).union_left (far i)).subset_compl_right
  have onU (i) := On.mono (W i).on_space (sites i)
  have key := abs_excess_sub_le₆ (δ := δ ε * B.unit s (α x)) d far o (fun i => ⟨onU i, le i⟩) a (W := fun a => (p a).rel (N a) (B.T <| v ·))
    (W' := fun a => (p a).rel (N a) fun _ => W')
    (fun a => by rw [Probe.rel_eq]; exact ((Plain.off (T := ⟨_, H, onU, d⟩) (n a) far).sup (.finsetSup fun e _ => plain onU (fun _ => le_rfl) a e))) fun a => by
      simp only [Probe.rel_eq, δ, sum_mul, ← top_eq, ← ties_eq_sup_starRelationsAt]
      have zero {Z : Ω.Sub Unit} : exc (B.top s ⊓ N a) (N a ⊔ Z ⊔ B.starDiagonals s (α x)) = 0 := excess_eq_zero₂.2 (by order)
      constructor
      · grw [(B.cuts s).exc_inf_sup_le_add_sum (B.plain_off off (n a)) (fun e => B.plain_D _ off (sub _ _ _) ..) (B.plain_starDiagonals ..) le_sup_right, zero, zero_add]
        exact sum_le_sum fun e m => (excess_mono₃ le_rfl (sup_le_sup_right (le_sup_of_le_right (le_sup_of_le m le_rfl)) _)).trans <|
          edge (onT a e.1 e.2) (onW a e.1 e.2) (unit _ ▸ (h e.2).into (a, e.1))
      have cuts : Cuts ⟨_, H, (o · |>.1), d⟩ (B.top s) := B.top_eq s ▸ .finsetInf fun i _ => .frame ⟨_, H, (o · |>.1), d⟩ i
      have p := plain (o · |>.1) le a; have q := Plain.off (T := ⟨_, H, (o · |>.1), d⟩) (n a) far
      have cut := (q.sup (.finsetSup (s := univ) fun e _ => p e)).inf_sup_le (o · |>.2) univ
      rw [← top_eq, ← ties_eq_sup_starRelationsAt] at cut
      grw [excess_mono₃ (le_inf inf_le_left cut) le_rfl, cuts.exc_inf_sup_le_add_sum q p (.finsetSup fun i _ => .inner (o i).2)
        (le_sup_of_le_right (B.ties_eq_sup_starRelationsAt .. ▸ sup_mono_fun fun _ _ => inf_le_right)), zero, zero_add]
      exact sum_le_sum fun e m => (excess_mono₃ le_rfl (sup_le_sup_right (le_sup_of_le_right (le_sup_of_le m le_rfl)) _)).trans <|
        edge (onW a e.1 e.2) (onT a e.1 e.2) ((excess_mono₃ inf_le_right le_rfl).trans (unit _ ▸ (h e.2).onto (a, e.1)))
  have big := prod_le_prod₀ (s := univ) (fun _ _ => exc_nonneg ..) fun j _ => size j
  have small : ∏ i, ((V i - ε) * B.unitAt s (α x) i) ≤ ∏ i, exc (W i).space (B.starRelationsAt s (α x) i) :=
    prod_le_prod₀ (fun i _ => mul_nonneg (sub_nonneg.2 (e1 i)) (star i)) fun i _ => by
      rw [excess_eq_rank_sub_rank_inf₂, rank, sub_mul]; exact sub_le_sub_left (unit _ ▸ (h i).rk_le) _
  rw [prod_congr rfl fun i _ => rank i] at key
  rw [prod_mul_distrib, ← StarFamily.unit] at key big small
  rw [← top_eq, ← ties_eq_sup_starRelationsAt, show exc (A ⊓ (univ.inf fun i => (W i).space).pow _) _ = r * _ from (div_eq_iff W'.unit_pos.ne').1 copy,
    show W'.unit = B.unit s (α x) from prod_congr rfl fun i _ => unit i] at key
  rw [Real.dist_eq, div_sub' u0.ne', abs_div, abs_of_pos u0, div_lt_iff₀ u0, mul_comm]
  unfold err at hi
  linarith [mul_lt_mul_of_pos_right hi u0, mul_le_mul_of_nonneg_left (sub_le_sub big small) (rk_nonneg A),
    mul_le_mul_of_nonneg_left small (Fintype.card I).cast_nonneg]

end StarFamily

theorem thin_edge [S.Smooth] {A A' : Frame Ω G P} {X : Ω.Sub Unit} (c : R.Countable) (sub : T.sites ⊆ R) (f : S.Fits T ψ) (f' : S.Fits M ψ) (d : Disjoint R M.sites)
    (mem : A ∈ S.frames) (mem' : A' ∈ S.frames) (off : Disjoint (R ∪ M.sites) A.sites) (off' : Disjoint R A'.sites) (w : A'.width = A.width + M.width) (x : On R X) (g)
    (pos : 0 < η) : ∀ᶠ β in G.thin, ∀ N, On R N → dist (exc (X ⊓ (A.space ⊓ M.space)) (N ⊔ M.D T (ψ.about g) ⊔ A.D M β) / (A.unit * (M.unit * β.area)))
      (exc (X ⊓ A'.space) (N ⊔ A'.D T (ψ.about g)) / A'.unit) < η := by
  let one (T : Frame Ω G P) : Tuple Ω G P Unit := ⟨fun _ => T, Subsingleton.pairwise⟩
  have sites (T) : (one T).sites = T.sites := Set.iUnion_const (ι := Unit) T.sites
  rw [Set.disjoint_union_left] at off
  let B : StarFamily Unit Unit S := ⟨Option.elim' (one A) fun _ => one M, Option.rec (fun _ => mem) fun _ _ => f'.mem, by rintro (_ | _) (_ | _) <;> simp [sites, off.2, off.2.symm]⟩
  filter_upwards [B.thin_chains (I := Unit) (E := Unit) (α := fun β _ _ => β) (U := one A') (v := some) univ (fun _ _ => tendsto_id) c (Option.rec (sites A ▸ off.1) fun _ => sites M ▸ d)
    ⟨sites A' ▸ off', fun _ => mem', fun i => by rw [StarFamily.width, sum_coe_sort univ fun b => ((B.T (some b)).frame i).width]; simpa using! w⟩
    (p := fun _ => ⟨fun _ => one T, fun _ _ => ψ.about g, fun _ _ => ⟨g⁻¹, by simpa [Cell.about_about]⟩, fun _ => sites T ▸ sub⟩)
    (fun _ _ => ⟨fun _ => by simpa using! f'.wide, by simp⟩) (Class.pi _ fun _ => x) pos] with β h N n
  have e (N : Ω.Sub Unit) : N.pow (Unit × Unit) = .pi fun _ => N := by ext; simp only [Lin.Sub.mem_pow, Lin.Sub.mem_pi, Prod.forall, Unique.forall_iff]
  have u : B.unit univ (fun _ _ => β) = A.unit * (M.unit * β.area) := by simp [StarFamily.unit, StarFamily.unitAt, Stars.jets, StarFamily.root, StarFamily.leaves, B, one]
  specialize h _ fun _ => n
  simp only [e, ← pi_inf, excess_pi₂, Fintype.sum_unique, u] at h
  simpa [StarFamily.top, StarFamily.starDiagonals, Probe.rel, hang, B, one, Tuple.space, Tuple.unit] using h

omit [IsRich Ω] in
theorem thin_box (f : S.Fits T ψ) (f' : S.Fits M ψ) (d : Disjoint M.sites T.sites) (pos : 0 < η) : ∀ᶠ β in G.thin, ∀ g x, letI N := M.translate g
    dist (N.K x β ⊓ T.space ⊔ N.D T ψ) (N.box T x β ψ) ≤ η * (M.unit * β.area) := by
  obtain ⟨δ, p, lo⟩ := (T.eventually_K_lower ψ (half_pos pos)).exists_gt
  obtain ⟨χ, ins, -, -, hi⟩ := ψ.exists_outside univ_mem (div_pos (half_pos pos) T.unit_pos)
  filter_upwards [(ψ.inside_lower p).inGraphs, ins.margin_right, S.thin_fits f'.mem] with β box margin fits g x
  set N := M.translate g
  have key {φ χ} (h : exc (T.K x φ) (T.K x χ) ≤ η / 2) (le : φ ≤ χ) : exc (N.box T x β φ) (N.box T x β χ) ≤ η / 2 * (M.unit * β.area) := by
    have a (φ) := Frame.excess_box_eq_mul (T := N) d x β φ
    simp only [excess_of_ge₂ (N.box_le ..), S.exc_K (fits.translate g), excess_of_ge₂ (T.K_le ..), N] at a
    rw [excess_of_ge₂ (T.K_anti x le)] at h
    rw [excess_of_ge₂ (show N.box T x β χ ≤ N.box T x β φ from sup_le_sup_left (inf_le_inf_left _ (T.K_anti x le)) _)]
    have : (M.translate g).unit = M.unit := rfl
    rw [this] at a
    nlinarith [a φ, a χ, mul_nonneg M.unit_pos.le β.area_nonneg]
  have a := (excess_mono₃ (sup_le le_sup_left (N.D_le_box T x box)) le_rfl).trans (key ((excess_le_dist₂ ..).trans (lo x).le) (ψ.inside_lower p).le)
  have le : N.box T x β χ ≤ N.K x β ⊓ T.space ⊔ N.D T ψ :=
    sup_le le_sup_left (by simpa only [Frame.K_zero, sup_comm] using S.le_D_sup (f'.translate g) f d (A := 0) (B := χ) (fits.translate g) x (by simpa))
  have b := (excess_mono₃ le_rfl le).trans
    (key ((excess_le_dist₂ ..).trans ((T.dist_K_of_le x ins.le).trans ((le_div_iff₀' T.unit_pos).1 (sub_le_iff_le_add'.2 hi)))) ins.le)
  rw [dist_eq_excess_add_excess]; linarith

omit [IsRich Ω] in
theorem thin_close (f : S.Fits T ψ) (f' : S.Fits M ψ) (d : Disjoint M.sites T.sites) (pos : 0 < η) {C : Set G} (c : IsCompact C) : ∀ᶠ β in G.thin, ∀ g ∈ C, ∀ x,
    dist (M.K x β ⊓ T.space ⊔ M.D T (ψ.about g)) (M.box T x β (ψ.about g)) ≤ η * (M.unit * β.area) := by
  obtain ⟨V, n, δ, p, h⟩ := Cell.eventually_thin.1 (thin_box f f' d pos)
  refine Cell.eventually_thin.2 ⟨_, c.eventually_forall_of_forall_eventually (x₀ := 1) (P := fun u g => g * u * g⁻¹ ∈ V) fun g _ =>
    Continuous.tendsto' (f := fun z : G × G => z.2 * z.1 * z.2⁻¹) (by fun_prop) _ _ (by simp) n, δ, p, fun β z supp peak g m x => ?_⟩
  have area : (Twigs.conj g⁻¹ β).area = β.area := by simp [Twigs.conj]
  have := h (Twigs.conj g⁻¹ β) (Cell.area_pos.1 (area ▸ Cell.area_pos.2 z))
    (fun u k => by rw [Twigs.conj, Cell.supp_translate_eq, Cell.supp_about_eq] at k; simpa [mul_assoc] using supp k g m) (by simpa [Twigs.conj] using peak) g⁻¹ (g • x)
  have e : (M.translate g⁻¹).K (g • x) (Twigs.conj g⁻¹ β) = M.K x β := (M.K_smul ..).trans (congrArg _ (by ext; simp [Twigs.conj]))
  simpa only [Frame.box, e, area, Frame.D_translate_left, inv_inv, T.K_smul] using! this

end SteinbergForms.Minors.Modules
