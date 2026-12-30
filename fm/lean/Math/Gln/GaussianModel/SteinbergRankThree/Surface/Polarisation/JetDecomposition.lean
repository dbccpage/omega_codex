import Gln.GaussianModel.SteinbergRankThree.Surface.Frames
import Gln.GaussianModel.MaassForms.Variety.Hull.Product
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
noncomputable section
namespace SteinbergRankThree.Stars
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Fintype ι] {T : Frame Ω G P} {L : ι → Frame Ω G P}
  {α φ χ : ι → Profile G} {β : Profile G} {ε : ℝ}

def spaces (L : ι → Frame Ω G P) : Ω.Sub Unit := univ.inf fun i => (L i).space

def kernels (L : ι → Frame Ω G P) (α : ι → Profile G) (x : P) : Ω.Sub Unit := univ.sup fun i => (L i).K x (α i)

def jets (L : ι → Frame Ω G P) (α : ι → Profile G) : ℝ := ∏ i, ((L i).unit * (α i).area)

theorem jets_nonneg (L : ι → Frame Ω G P) (α) : 0 ≤ jets L α := prod_nonneg fun i _ => mul_nonneg (L i).unit_pos.le (α i).area_nonneg

theorem jets_pos (L : ι → Frame Ω G P) (z : ∀ i, α i ≠ 0) : 0 < jets L α :=
  prod_pos fun i _ => mul_pos (L i).unit_pos (Divisor.area_pos.2 (z i))

theorem jets_mono (L : ι → Frame Ω G P) (l : ∀ i, φ i ≤ α i) : jets L φ ≤ jets L α := by
  unfold jets; gcongr with i
  exacts [fun i _ => mul_nonneg (L i).unit_pos.le (φ i).area_nonneg, (L i).unit_pos.le, l i]

theorem tendsto_jets (L : ι → Frame Ω G P) (α : ι → Profile G) : Tendsto (fun δ => jets L fun i => (α i).lower δ) (𝓝[>] 0) (𝓝 (jets L α)) :=
  (tendsto_finsetProd _ fun i _ => (α i).tendsto_area_lower.const_mul _).mono_left nhdsWithin_le_nhds

theorem exists_margins (L : ι → Frame Ω G P) (α : ι → Profile G) (e : 0 < ε) :
    ∃ φ χ : ι → Profile G, (∀ i, (φ i).Inside (α i)) ∧ (∀ i, (α i).Inside (χ i)) ∧ jets L χ - jets L φ ≤ ε := by
  obtain ⟨δ, a, d⟩ := (((tendsto_jets L α).eventually (le_mem_nhds (sub_lt_self _ (half_pos e)))).and self_mem_nhdsWithin).exists
  have t : Tendsto (fun r => ∏ i, ((L i).unit * ((α i).area + r))) (𝓝[>] 0) (𝓝 (jets L α)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp [jets])).mono_left nhdsWithin_le_nhds
  obtain ⟨r, b, p⟩ := ((t.eventually (ge_mem_nhds (lt_add_of_pos_right _ (half_pos e)))).and self_mem_nhdsWithin).exists
  choose χ h using fun i => (α i).exists_outside univ_mem p
  have : jets L χ ≤ ∏ i, ((L i).unit * ((α i).area + r)) := by
    unfold jets; gcongr with i
    exacts [fun i _ => mul_nonneg (L i).unit_pos.le (χ i).area_nonneg, (L i).unit_pos.le, (h i).2.2.2]
  exact ⟨_, χ, fun i => (α i).inside_lower d, fun i => (h i).1, by linarith⟩

theorem kernels_anti (l : ∀ i, φ i ≤ α i) (x : P) : kernels L α x ≤ kernels L φ x := sup_mono_fun fun i _ => (L i).K_anti x (l i)

section
variable {Z : Set Site} {s : Finset ι}

omit [Fintype ι] in
theorem on_inf (d : ∀ i ∈ s, Disjoint Z (L i).sites) : On Zᶜ (s.inf fun i => (L i).space) :=
  inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun i m => On.compl (L i).on_space (d i m)

omit [Fintype ι] in
theorem on_sup (d : ∀ i ∈ s, Disjoint Z (L i).sites) (α : ι → Profile G) (x) : On Zᶜ (s.sup fun i => (L i).K x (α i)) :=
  sup_induction (Class.bot _) (fun _ a _ b => Class.sup _ a b) fun i m => On.compl ((L i).on_K ..) (d i m)

theorem on_spaces (d : ∀ i, Disjoint Z (L i).sites) : On Zᶜ (spaces L) := on_inf fun i _ => d i

theorem on_kernels (d : ∀ i, Disjoint Z (L i).sites) (α x) : On Zᶜ (kernels L α x) := on_sup (fun i _ => d i) α x

variable (d : Pairwise fun i j => Disjoint (L i).sites (L j).sites)
include d

theorem prod_sys (α : ι → Profile G) (x) : ∏ i, sys (L i).space ((L i).K x (α i)) = sys (spaces L) (kernels L α x) := by
  unfold spaces kernels
  induction (univ : Finset ι) using Finset.cons_induction with
  | empty => rfl
  | cons i s n h =>
    have e j (m : j ∈ s) : Disjoint (L i).sites (L j).sites := d fun e => n (e ▸ m)
    rw [prod_cons, h, inf_cons, sup_cons, sys_mul (L i).on_space ((L i).on_K ..) (on_inf e) (on_sup e α x)]

theorem excess_kernels_eq_prod₂ (α : ι → Profile G) (x) : exc (spaces L) (kernels L α x) = ∏ i, exc (L i).space ((L i).K x (α i)) := by
  simp only [← Sys.rank_sys, ← prod_sys d]
  exact map_prod (⟨⟨Sys.rank, Sys.rank_one⟩, Sys.rank_mul⟩ : Sys Ω →* ℝ) ..

theorem excess_kernels_le (α : ι → Profile G) (x) : exc (spaces L) (kernels L α x) ≤ jets L α := by
  rw [excess_kernels_eq_prod₂ d, jets]; gcongr with i; exacts [fun _ _ => exc_nonneg .., (L i).excess_space_le₂ ..]

theorem spaces_inf_le (α : ι → Profile G) (x) : spaces L ⊓ kernels L α x ≤ univ.sup fun i => (L i).K x (α i) ⊓ spaces L := by
  unfold spaces kernels
  induction (univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons i s n h =>
    have e j (m : j ∈ s) : Disjoint (L i).sites (L j).sites := d fun e => n (e ▸ m)
    rw [inf_cons, sup_cons, sup_cons, kernel_inf_sup (L i).on_space ((L i).on_K ..) (on_inf e) (on_sup e α x)]
    refine sup_le_sup (by order) ((inf_le_inf_left _ h).trans ?_)
    have := inf_pow_finsetSup (s := s) (Q := fun j => (L j).K x (α j) ⊓ s.inf fun i => (L i).space) fun j m =>
      On.indep_compl (L i).on_space (Class.inf _ (On.compl ((L j).on_K ..) (e j m)) (on_inf e))
    simp only [pow_unit] at this
    exact this.trans_le (sup_mono_fun fun j _ => by order)

end

theorem exc_inf_finsetInf_le₂ (s : Finset κ) (N : Ω.Sub Unit) (A B : κ → Ω.Sub Unit) : exc (N ⊓ s.inf A) (s.inf B) ≤ ∑ j ∈ s, exc (N ⊓ A j) (B j) := by
  induction s using Finset.cons_induction with
  | empty => simp [excess_eq_zero₂.2]
  | cons j s n h =>
    rw [inf_cons, inf_cons, sum_cons, inf_inf_distrib_left]
    exact (excess_inf_inf ..).trans (by gcongr)

theorem excess_inf_eq_sub₅ {N A B : Ω.Sub Unit} (l : B ≤ A) : exc (N ⊓ A) B = exc N B - exc N A := by
  have := excess_inf_eq_add₂ N A B
  rw [inf_eq_right.2 l] at this; linarith

variable [Complete Ω] {S : Surface Ω G P}

def starRelations₂ (T : Frame Ω G P) (L : ι → Frame Ω G P) (α : ι → Profile G) : Ω.Sub Unit := univ.sup fun i => T.D (L i) (α i)

theorem starRelations_le₂ (h : ∀ i, InGraphs (α i) β (φ i)) (x) : starRelations₂ T L α ≤ T.K x β ⊔ kernels L φ x :=
  Finset.sup_le fun i m => (T.D_le_box _ x (h i)).trans (sup_le_sup inf_le_left (inf_le_right.trans (le_sup (f := fun i => (L i).K x (φ i)) m)))

variable (s : S.IsStar T L α)
include s

theorem excess_kernels_eq_jets (l : ∀ i, φ i ≤ α i) (x) : exc (spaces L) (kernels L φ x) = jets L φ :=
  (excess_kernels_eq_prod₂ s.leaves ..).trans (prod_congr rfl fun i _ => S.exc_K ((s.fits i).mono (l i)) x)

theorem thin_layer (h : ∀ i, (α i).Inside (χ i)) : ∀ᶠ γ : Profile G in thin G, ∀ (x) (g : G) {A C}, S.Fits T C → C ≤ A + γ.about g →
    exc (T.K x A ⊓ spaces L) (starRelations₂ T L α ⊔ T.K x C ⊓ spaces L) ≤ exc (T.K x A) (T.K x C) * jets L χ := by
  classical
  filter_upwards [eventually_all.2 fun i => S.thin_le_D_sup (h i)] with γ m x g A C f l
  have o := on_spaces s.root
  have o' := on_kernels s.root χ (g • x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (excess_kernels_le s.leaves χ (g • x)) (exc_nonneg ..))
  rw [← excess_inf_sup_of_on_compl₂ (T.on_K ..) (T.on_K ..) o o', ← excess_self_inf₃ _ (T.K x C ⊔ _), kernel_inf_sup (T.on_K ..) (T.on_K ..) o o']
  refine excess_mono₃ le_rfl (sup_le (le_sup_of_le_right (by order)) ((inf_le_inf_left _ (spaces_inf_le s.leaves ..)).trans ?_))
  have := inf_pow_finsetSup (s := univ) (Q := fun j => (L j).K (g • x) (χ j) ⊓ spaces L) fun j _ =>
    On.indep_compl (T.on_K x A) (Class.inf _ (On.compl ((L j).on_K ..) (s.root j)) o)
  simp only [pow_unit] at this
  refine this.trans_le (Finset.sup_le fun i u => ?_)
  have e : spaces L = (L i).space ⊓ (univ.erase i).inf fun j => (L j).space := by rw [← inf_insert (f := fun j => (L j).space), insert_erase u, spaces]
  have r : On (T.sites ∪ (L i).sites)ᶜ ((univ.erase i).inf fun j => (L j).space) :=
    on_inf fun j m => (s.root j).union_left (s.leaves (ne_of_mem_erase m).symm)
  have w : S.Fits T (α i) := ⟨s.mem, (s.fits i).small,
    (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => (α j).peak_nonneg) u) S.bound_pos.le).trans s.wide⟩
  have k := inf_le_inf_right ((univ.erase i).inf fun j => (L j).space) (m i w (s.fits i) (s.root i) x g f l)
  rw [(On.indep_compl (T.on_D ..) r).sup_inf (On.indep_compl (Class.inf _ (On.inl (T.on_K ..)) (On.inr (L i).on_space)) r)] at k
  rw [e]
  exact le_trans (by order) (k.trans (sup_le_sup (inf_le_left.trans (le_sup (f := fun i => T.D (L i) (α i)) u)) (inf_assoc ..).le))

theorem excess_tiles_le (a : ∀ i, φ i ≤ α i) (x : P) (γ : κ → Profile G) (y : κ → P) (f : S.Fits T β) (l : ∀ j, γ j ≤ β)
    (h : ∀ j {A C}, S.Fits T C → C ≤ A + γ j →
      exc (T.K x A ⊓ spaces L) (starRelations₂ T L α ⊔ T.K x C ⊓ spaces L) ≤ exc (T.K x A) (T.K x C) * jets L χ) (r : Finset κ) :
    exc (T.space ⊓ spaces L) (starRelations₂ T L α ⊔ T.K x (r.sup γ) ⊓ spaces L) -
      exc (T.space ⊓ spaces L) (r.inf fun j => T.K x (γ j) ⊔ kernels L φ (y j)) ≤ exc T.space (T.K x (r.sup γ)) * (jets L χ - jets L φ) := by
  induction r using Finset.cons_induction with
  | empty => simp [T.K_zero, excess_eq_zero₂.2]
  | cons j r u i =>
    rw [sup_cons, inf_cons, sup_comm (γ j), inf_comm _ (r.inf _), excess_inf_eq_add₂ _ (r.inf _)]
    have h₁ := h j (A := r.sup γ) (C := r.sup γ ⊔ γ j) (f.mono (sup_le (Finset.sup_le fun j _ => l j) (l j))) (sup_le le_self_add le_add_self)
    have h₂ := excess_triangle₄ (T.space ⊓ spaces L) (starRelations₂ T L α ⊔ T.K x (r.sup γ) ⊓ spaces L) (starRelations₂ T L α ⊔ T.K x (r.sup γ ⊔ γ j) ⊓ spaces L)
    have h₃ := excess_sup_le₂ (starRelations₂ T L α) (T.K x (r.sup γ) ⊓ spaces L) (starRelations₂ T L α ⊔ T.K x (r.sup γ ⊔ γ j) ⊓ spaces L)
    have k : T.K x (r.sup γ) ⊓ spaces L ≤ T.space ⊓ spaces L ⊓ r.inf fun j => T.K x (γ j) ⊔ kernels L φ (y j) :=
      le_inf (inf_le_inf_right _ (T.K_le x _)) (Finset.le_inf fun k m => inf_le_of_left_le (le_sup_of_le_left (T.K_anti x (le_sup m))))
    have h₄ := excess_mono₃ k (le_refl (T.K x (γ j) ⊔ kernels L φ (y j)))
    have e := excess_inf_eq_sub₅ (N := T.space) (T.K_anti x (le_sup_left : r.sup γ ≤ _ ⊔ γ j))
    rw [inf_eq_right.2 (T.K_le x _)] at e
    rw [excess_inf_sup_of_on_compl₂ (T.on_K x _) (T.on_K x _) (on_spaces s.root) (on_kernels s.root φ _), excess_kernels_eq_jets s a, ← excess_self_inf₃, ← T.K_sup, e] at h₄
    rw [excess_eq_zero₂.2 (le_sup_left (a := starRelations₂ T L α))] at h₃
    rw [e] at h₁
    linarith

theorem exists_tiles (a : ∀ i, (φ i).Inside (α i)) (b : ∀ i, (α i).Inside (χ i)) {t : Set (Profile G)} (m : t ∈ thin G) :
    ∃ δ > 0, ∀ (x) (β : Profile G), tsupport β ⊆ S.nhd → (∀ u, β u ≤ δ) → ∀ ε > 0, ∃ (n : ℕ) (y : Fin n → P) (γ : Fin n → Profile G),
      (∀ j, γ j ∈ t) ∧ ∑ j, (γ j).area ≤ β.area ∧
        exc (T.space ⊓ spaces L ⊓ univ.inf fun j => T.K (y j) (γ j) ⊔ kernels L α (y j)) (starRelations₂ T L α ⊔ T.K x β) ≤
          T.unit * (β.area * (jets L χ - jets L φ) + ε) := by
  obtain ⟨V, v, δ, d, h⟩ := eventually_thin.1 (((thin_layer s b).and (eventually_all.2 fun i => (a i).inGraphs)).and m)
  refine ⟨min δ (T.width / S.bound), lt_min d (div_pos T.width_pos S.bound_pos), fun x β sm th ε e => ?_⟩
  have f : S.Fits T β := ⟨s.mem, sm, (le_div_iff₀' S.bound_pos).1 (Divisor.peak_le.2 fun u => (th u).trans (min_le_right ..))⟩
  obtain ⟨n, γ, g, p, dj, lo, hi⟩ := β.exists_tiles v e
  replace h j := h (γ j) (p j).1 ((subset_tsupport _).trans (p j).2.1) fun u => by
    simpa using ((Divisor.le_def.1 (p j).2.2 (u * g j)).trans (th _)).trans (min_le_left ..)
  refine ⟨n, (g · • x), γ, fun j => (h j).2, hi, ?_⟩
  simp only [T.K_smul]
  have key := excess_tiles_le s (fun i => (a i).le) x _ (g · • x) f (fun j => (p j).2.2) (fun j => (h j).1.1 x (g j)) univ
  have le := Finset.sup_le (s := univ) fun j _ => (p j).2.2
  have ar : (univ.sup fun j => (γ j).about (g j)).area = ∑ j, (γ j).area := by
    simp only [Divisor.finsetSup_eq_sum (dj.set_pairwise _), Divisor.area_sum (dj.set_pairwise _), Divisor.area_about]
  generalize (univ.sup fun j => (γ j).about (g j)) = C at key le ar
  have l : starRelations₂ T L α ⊔ T.K x β ≤ univ.inf fun j => T.K x ((γ j).about (g j)) ⊔ kernels L φ (g j • x) :=
    Finset.le_inf fun j _ => sup_le (by rw [← T.K_smul]; exact starRelations_le₂ (h j).1.2 _) (le_sup_of_le_left (T.K_anti x (p j).2.2))
  refine (excess_mono₃ (inf_le_inf_left _ (inf_mono_fun fun j _ => sup_le_sup_left (kernels_anti (fun i => (a i).le) _) _)) le_rfl).trans ?_
  have h₁ := excess_triangle₄ (T.space ⊓ spaces L) (starRelations₂ T L α ⊔ T.K x C ⊓ spaces L) (starRelations₂ T L α ⊔ T.K x β)
  have h₂ := (excess_sup_sup (starRelations₂ T L α) (T.K x C ⊓ spaces L) (starRelations₂ T L α) (T.K x β)).trans
    (add_le_add (excess_self₃ _).le ((excess_mono₃ inf_le_left le_rfl).trans (T.exc_le x le)))
  have h₃ := mul_le_mul_of_nonneg_right ((excess_mono₃ le_rfl (T.K_anti x le)).trans (T.excess_space_le₂ x β))
    (sub_nonneg.2 (jets_mono L fun i => (a i).le.trans (b i).le))
  rw [excess_inf_eq_sub₅ l]
  rw [ar] at h₂
  linarith [mul_le_mul_of_nonneg_left lo T.unit_pos.le]

theorem exists_thin_list {t : Set (Profile G)} (m : t ∈ thin G) (e : 0 < ε) {a b : ℝ}
    (ha : T.width + ∑ i, ((L i).width - S.bound * (α i).peak) = a) (hb : T.width + ∑ i, ((L i).width + S.bound * (α i).peak) = b) :
    ∃ (κ : Type) (_ : Fintype κ) (y : κ → P) (γ : κ → Profile G), (∀ j, γ j ∈ t) ∧ ∑ j, (γ j).area ≤ b ^ 2 + ε ∧
      letI I := univ.inf fun j => T.K (y j) (γ j) ⊔ kernels L α (y j)
      T.unit * a ^ 2 * jets L α - ε ≤ exc (T.space ⊓ spaces L) I ∧
        exc (T.space ⊓ spaces L ⊓ I) (starRelations₂ T L α) ≤ T.unit * (b ^ 2 - a ^ 2) * jets L α + ε := by
  have lim : Tendsto (fun r => T.unit * ((b ^ 2 + r) * r + r) + T.unit * r * jets L α) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨r, small, r0, r1⟩ := ((lim.eventually (ge_mem_nhds e)).and (Ioo_mem_nhdsGT e)).exists
  obtain ⟨φ, χ, lo, hi, near⟩ := exists_margins L α r0
  obtain ⟨δ, d, h⟩ := exists_tiles s lo hi m
  obtain ⟨n, x, β, f, ar, big⟩ := S.exists_list s (lt_min d r0)
  choose k y γ th le h using fun j : Fin n =>
    h (x j) (β j) (f j).1 (fun u => ((f j).2 u).trans (min_le_left ..)) (r / n) (div_pos r0 (mod_cast j.pos))
  have up := S.star_le s
  rw [hb] at ar up
  rw [ha] at big
  replace ar : ∑ j, (β j).area ≤ b ^ 2 + r := by linarith [min_le_right δ r]
  refine ⟨Σ j, Fin (k j), inferInstance, fun p => y p.1 p.2, fun p => γ p.1 p.2, fun p => th .., ?_, ?_⟩
  · rw [Fintype.sum_sigma]; exact (sum_le_sum fun j _ => le j).trans (by linarith)
  rw [← univ_sigma_univ, inf_sigma]
  have u := T.unit_pos
  have z := jets_nonneg L α
  have c := (exc_inf_finsetInf_le₂ univ _ _ _).trans (sum_le_sum fun j _ => h j)
  rw [← mul_sum, sum_add_distrib, ← sum_mul] at c
  replace c := c.trans (c := T.unit * ((b ^ 2 + r) * r + r)) (by
    have := sub_nonneg.2 (jets_mono L fun i => (lo i).le.trans (hi i).le)
    gcongr; obtain rfl | p := n.eq_zero_or_pos
    · simp [r0.le]
    · simp [mul_div_cancel₀, p.ne'])
  generalize (univ.inf fun j => univ.inf fun i => T.K (y j i) (γ j i) ⊔ kernels L α (y j i)) = I at c
  set J := univ.inf fun j => starRelations₂ T L α ⊔ T.K (x j) (β j)
  set N := T.space ⊓ spaces L
  change _ * jets L α ≤ exc N J at big
  change exc N (starRelations₂ T L α) ≤ _ * jets L α at up
  have h₁ := excess_inf_eq_sub₅ (N := N) (Finset.le_inf fun _ _ => le_sup_left : starRelations₂ T L α ≤ J)
  have h₂ := excess_triangle₄ (N ⊓ I) (N ⊓ J) (starRelations₂ T L α)
  have h₃ := excess_triangle₄ N (N ⊓ I) J
  have h₄ : T.unit * min δ r * jets L α ≤ T.unit * r * jets L α := by gcongr; exact min_le_right ..
  rw [excess_inf_right_of_le₂ inf_le_left] at h₂
  rw [excess_self_inf₃] at h₃
  constructor <;> linarith

end SteinbergRankThree.Stars
