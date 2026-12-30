import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Multiplicities
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Stars Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {W Y A B : Ω.Sub Unit} {Λ ε w p r x : ℝ}

theorem rawHull_mem (l : 0 ≤ Λ) (c : k (W ⊓ B)) (y : Y ≤ W) : rawHull k Λ Y A - exc Y B ∈
    Set.Icc (rawHull k Λ W A - exc W B - Λ * exc (W ⊓ B) A) (Λ * exc (W ⊓ B) A) := by
  have e : exc Y (W ⊓ B) = exc Y B := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 y]
  refine ⟨le_sub_iff_add_le.2 (le_rawHull fun C m => ?_), by linarith [rawHull_le (N := Y) (A := A) l c]⟩
  have h : exc W (Y ⊔ W ⊓ B) = exc W (W ⊓ B) - exc Y (W ⊓ B) := by simp [exc, ← sup_assoc, sup_eq_left.2 y]
  have a := excess_triangle₄ W (Y ⊔ W ⊓ B) (C ⊔ W ⊓ B)
  have b : exc (Y ⊔ W ⊓ B) (C ⊔ W ⊓ B) ≤ exc Y C := by simpa using excess_sup_sup Y (W ⊓ B) C (W ⊓ B)
  rw [e, excess_self_inf₃] at h
  grw [rawHull_le l (Class.sup _ m c), excess_sup_le₂ C]; linarith

theorem abs_mean_le {a b : ℤˣ → ℝ} (h : ∀ e, |a e - b e| ≤ ε) : |(∑ e, a e) / 2 - (∑ e, b e) / 2| ≤ ε := by
  grw [← sub_div, ← sum_sub_distrib, abs_div, abs_sum_le_sum_abs, sum_le_sum fun e _ => h e]; simp

variable {G : HaarGroup} {P ι : Type} [MulAction G P] [Fintype ι]

omit [Fintype ι] in
theorem sys_mul_prod {Z : Set Site} {S : ι → Set Site} {N K : ι → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (S i) (S j))
    (n : ∀ i, On (S i) (N i)) (k : ∀ i, On (S i) (K i)) (s : Finset ι) (z : ∀ i ∈ s, Disjoint Z (S i)) (w : On Z W) (a : On Z A) :
    sys W A * ∏ i ∈ s, sys (N i) (K i) = sys (W ⊓ s.inf N) (A ⊔ s.sup K) := by
  induction s using Finset.cons_induction generalizing Z W A with
  | empty => simp
  | cons i s m h =>
    rw [prod_cons, inf_cons, sup_cons, ← mul_assoc, ← inf_assoc, ← sup_assoc,
      sys_mul w a (On.mono (n i) (z i (by simp)).subset_compl_left) (On.mono (k i) (z i (by simp)).subset_compl_left)]
    exact h (Z := Z ∪ S i) (fun j u => (z j (by simp [u])).union_left (d fun e => m (e ▸ u))) ((On _).inf (On.inl w) (On.inr (n i)))
      ((On _).sup (On.inl a) (On.inr (k i)))

variable [Complete Ω] {S : Surface Ω G P} (v : S.Var) {R : Frame Ω G P} {L : ι → Frame Ω G P} {α : ι → Profile G} {N : ι → Ω.Sub Unit}

theorem eventually_excess_relations_le (s : S.IsStar R L α) (e : 0 < ε) (x : P) : ∀ᶠ β : Profile G in (⊥ : Level G).thin,
    exc (R.space ⊓ spaces L ⊓ starRelations₂ R L α) (R.K x β ⊔ kernels L α x) ≤ R.unit * β.area * ε := by
  obtain ⟨φ, χ, a, b, near⟩ := exists_margins L α e
  have := jets_mono L fun i => (b i).le
  filter_upwards [eventually_all.2 fun i => Level.Fixes.inGraphs Level.bot_fixes (a i),
    S.level_fits (U := ⊥) (show S.nhd ∈ 𝓝ˢ {1} from nhdsSet_singleton (X := G) ▸ S.nhd_mem) s.mem] with β i f
  have h {φ} (l : ∀ i, φ i ≤ α i) : exc (R.space ⊓ spaces L) (R.K x β ⊔ kernels L φ x) = R.unit * β.area * jets L φ := by
    rw [← Sys.rank_sys, ← sys_mul R.on_space (R.on_K ..) (on_spaces s.root) (on_kernels s.root ..), Sys.rank_mul, Sys.rank_sys, Sys.rank_sys,
      S.exc_K f, excess_kernels_eq_jets s l]
  grw [starRelations_le₂ i x, excess_inf_eq_sub₅ (sup_le_sup_left (kernels_anti (fun i => (a i).le) x) _), h fun _ => le_rfl, h fun i => (a i).le, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg R.unit_pos.le β.area_nonneg)

theorem eventually_star_estimate (s : S.IsStar R L α) (r : R ∈ v.frames) (m : ∀ i, L i ∈ v.frames) (z : ∀ i, α i ≠ 0) (le : ∀ i, N i ≤ (L i).space)
    (hw : R.width + ∑ i, (L i).width = w) (hp : S.bound * ∑ i, (α i).peak = p) (l : w ^ 2 ≤ Λ) (e : 0 < ε) :
    ∀ᶠ β : Profile G in (⊥ : Level G).thin, |rawHull v.const (Λ / β.area) (R.space ⊓ univ.inf N) (R.K v.pt β ⊔ kernels L α v.pt) /
      (R.unit * jets L α) - count R L α N| ≤ 17 * w * p + ε := by
  have u := v.tower.small
  have := R.unit_pos; have := jets_pos L z; have n := (sq_nonneg w).trans l
  have p0 : 0 ≤ p := hp ▸ mul_nonneg S.bound_pos.le (sum_nonneg fun i _ => (α i).peak_nonneg)
  have pw : p ≤ w := by linarith [s.wide, sum_nonneg fun i (_ : i ∈ univ) => (L i).width_pos.le]
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (1 + Λ)
  have c : v.const (R.space ⊓ spaces L ⊓ starRelations₂ R L α) := Class.inf _ (Class.inf _ (v.const_space r) <|
    inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun i _ => v.const_space (m i)) <|
      sup_induction (Class.bot _) (fun _ a _ b => Class.sup _ a b) fun i u => v.const_D r (m i) (s.root i) ⟨s.mem, (s.fits i).small,
        (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => (α j).peak_nonneg) u) S.bound_pos.le).trans s.wide⟩ (s.fits i)
  filter_upwards [eventually_excess_relations_le s (ε := δ * jets L α) (by positivity) v.pt, S.level_fits u s.mem, Level.thin_ne_zero _,
    Surface.Var.Leaves.le_hull u R.width_pos ⟨m, s.fits, fun _ => Level.bot_fixes, z⟩ hw hp (hp ▸ s.wide) d] with β t f β0 h
  have := Divisor.area_pos.2 β0
  obtain ⟨lo, hi⟩ := rawHull_mem (A := R.K v.pt β ⊔ kernels L α v.pt) (Λ := Λ / β.area) (by positivity) c
    (inf_le_inf_left _ (inf_mono_fun fun i _ => le i))
  replace h := h R r rfl Λ n
  rw [min_eq_right l, Sys.hull_eq_div, Sys.rank_mul, v.rank_pad f, v.rank_prod_pad s.fits, ← mul_div_assoc, mul_right_comm R.unit,
    mul_comm β.area, mul_div_mul_right _ _ this.ne', le_div_iff₀ (by positivity)] at h
  simp only [Surface.Var.pad] at h
  rw [prod_sys s.leaves, sys_mul R.on_space (R.on_K ..) (on_spaces s.root) (on_kernels s.root ..), Sys.raw_sys_eq_unnormalisedHull] at h
  have star : exc (R.space ⊓ spaces L) (starRelations₂ R L α) ≤ _ := S.star_le s
  rw [sum_add_distrib, ← mul_sum, ← add_assoc, hw, hp, ← jets] at star
  replace t := (mul_le_mul_of_nonneg_left t (show 0 ≤ Λ / β.area by positivity)).trans_eq (show _ = Λ * δ * (R.unit * jets L α) by field_simp)
  have q : 0 < R.unit * jets L α := by positivity
  have := pw.trans' p0
  rw [count, ← sub_div, abs_div, abs_of_pos q, div_le_iff₀ q, abs_le]
  constructor <;> linarith [mul_lt_mul_of_pos_right small q, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pw p0) q.le,
    show 0 ≤ (17 * w * p + δ) * (R.unit * jets L α) by positivity]

namespace Pair

variable (A : Pair Ω G P) {s : ι → ℤˣ} {u : ι → G}

def sys (s : ℤˣ) (u : G) (α : Profile G) : Sys Ω := Maass.sys (A.N s) (A.T.K v.pt (u • α))

def share (s : ℤˣ) (u : G) (α : Profile G) : ℝ := (A.sys v s u α).rank / (A.T.unit * α.area)

theorem share_mem {α} (f : S.Fits A.T α) (s u) : A.share v s u α ∈ Set.Icc 0 1 := by
  have n := mul_nonneg A.T.unit_pos.le α.area_nonneg
  refine ⟨div_nonneg (Sys.rank_nonneg _) n, div_le_one_of_le₀ ?_ n⟩
  grw [sys, Sys.rank_sys, A.le s]; exact (S.exc_K (f.translate u) _).le

variable {v A}

variable (m : A.T ∈ v.frames) (c : ∀ s, v.const (A.N s)) (f : ∀ i, S.Fits A.T (α i)) (z : ∀ i, α i ≠ 0)
  (hw : r + Fintype.card ι * A.T.width = w) (hp : S.bound * ∑ i, (α i).peak = p) (wide : p ≤ r) (l : w ^ 2 ≤ Λ) (e : 0 < ε)
include m c f z hw hp wide l e

theorem Apart.eventually_count {g} (d : A.Apart R g) (mem : R ∈ v.frames) (width : R.width = r) (s : ι → ℤˣ) (u : ι → G) :
    ∀ᶠ β : Profile G in (⊥ : Level G).thin,
      |(∏ i, A.share v (s i) (u i) (α i)) * (β.area * (v.pad R β * ∏ i, A.sys v (s i) (u i) (α i)).hull v.const (Λ / β.area)) -
        count R (fun i => (A.T.translate (u i)).move (g i)) α fun i => perm (g i) (A.N (s i))| ≤ 17 * w * p + ε := by
  subst width
  have sub i := Set.image_mono (f := g i) A.subset
  have star : S.IsStar R (fun i => (A.T.translate (u i)).move (g i)) α := ⟨v.subset mem, hp ▸ wide, fun i => ((f i).translate _).move _,
    fun i => (d.root i).mono_right (sub i), fun i j n => (d.leaves n).mono (sub i) (sub j)⟩
  filter_upwards [eventually_star_estimate v (N := fun i => perm (g i) (A.N (s i))) star mem (fun i => v.move_mem (v.translate_mem m _) _) z
    (fun i => by simpa using A.le _) (by simpa using hw) hp l e, S.level_fits v.tower.small star.mem, Level.thin_ne_zero _] with β h b β0
  have := Divisor.area_pos.2 β0; have := R.unit_pos; have := (sq_nonneg w).trans l
  have e := sys_mul_prod (K := fun i => ((A.T.translate (u i)).move (g i)).K v.pt (α i)) d.leaves (fun i => On.image (A.on_N (s i)) (g i))
    (fun i => On.mono (On.image (A.T.on_K ..) _) (sub i)) univ (fun i _ => d.root i) R.on_space (R.on_K v.pt β)
  conv_lhs at e => simp only [Frame.move_K, sys_perm]
  rw [← Sys.raw_sys_eq_unnormalisedHull, kernels, ← e, ← Surface.Var.pad] at h
  rw [← Sys.rank_mul_hull (Sys.source_mem_mul (v.source_pad mem β) <| prod_induction _ (fun X : Sys Ω => v.const X.source)
    (fun _ _ => Sys.source_mem_mul) (Sys.Over.one (F := ⊤)).1 fun i _ => Sys.source_mem_sys.2 (c _)) (by positivity)] at h
  change |(v.pad R β * ∏ i, A.sys v (s i) (u i) (α i)).rank * (v.pad R β * ∏ i, A.sys v (s i) (u i) (α i)).hull _ _ /
    (_ * ∏ i, A.T.unit * _) - _| ≤ _ at h
  rw [Sys.rank_mul, v.rank_pad b, show Sys.rank (∏ i, _) = ∏ i, Sys.rank _ from
    map_prod (⟨⟨Sys.rank, Sys.rank_one⟩, Sys.rank_mul⟩ : Sys Ω →* ℝ) ..] at h
  convert h using 3
  simp only [share, prod_div_distrib]; field_simp

theorem exists_root (h : x ∈ A.counts v.frames r s u α) : ∃ R ∈ v.frames, R.width = r ∧ ∀ᶠ β : Profile G in (⊥ : Level G).thin,
    |(∑ e : ℤˣ, (∏ i, A.share v (e * s i) (u i) (α i)) *
      (β.area * (v.pad R β * ∏ i, A.sys v (e * s i) (u i) (α i)).hull v.const (Λ / β.area))) / 2 - x| ≤ 17 * w * p + ε := by
  obtain ⟨R, mem, g, width, d, rfl⟩ := h
  exact ⟨R, mem, width, (eventually_all.2 fun σ => d.eventually_count m c f z hw hp wide l e mem width (σ * s ·) u).mono fun _ => abs_mean_le⟩

end Pair

end SteinbergRankThree.Picard.Wild
