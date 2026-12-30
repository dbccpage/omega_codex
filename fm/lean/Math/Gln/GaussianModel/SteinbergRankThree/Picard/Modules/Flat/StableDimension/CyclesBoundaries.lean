import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.TightSubspaces

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Family

noncomputable section

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {α ι β : Type} [Fintype α] [Fintype ι] [Fintype β] {κ ω : ℕ → ℝ} {Y Y' : ℕ → Sys Ω}
  {f : Copy V} {R : ℕ → Set Site}

namespace Spot

variable {S : Set Site} {N : Ω.Sub ι} {P : Ω.Sub Unit}

theorem image_inf_pow {f : Ω.Map ι β} (o : On S f.graph) (n : On S N) (p : On Sᶜ P) : f.image (N ⊓ P.pow ι) = f.image N ⊓ P.pow β :=
  (le_inf (f.image_mono inf_le_left) ((f.image_mono inf_le_right).trans (Dims.image_pow_le o p))).antisymm (Dims.le_image_inf_pow o n p)

theorem image_right_le {t : Ω.Map Unit Unit} {X : Ω.Sub (ι × Unit)} (i : Indep X t.graph) : (t.right ι).image X ≤ X := Lin.Map.image_le_iff.2 fun x m => by
  obtain ⟨z, h, e⟩ := (tens_map i .fst).le (show (fun p => x p.1) ∈ _ from
    mem_tens.2 ⟨fun _ => m, fun j => ⟨Sum.elim (fun _ => x j) (t fun _ => x j), Lin.Map.mem_graph.2 rfl, by simp⟩⟩)
  obtain ⟨a, b⟩ := mem_tens.1 h
  rw [Lin.Map.mem_preimage]; convert a (.inr ()) with j
  rw [← congrFun (Lin.Map.mem_graph.1 (b j)) (), Lin.Map.right_apply]
  exact congrArg (t · ()) (funext fun k => by simpa using (congrFun e (j, k)).symm)

omit [Tensor Ω] in
theorem pow_eq_pi : P.pow (ι × Unit) = .pi fun _ => P := by ext; simp [Unique.forall_iff]

end Spot

namespace Sheaf

variable (X : ι → Sheaf V) {X' : β → Sheaf V} (n : ℕ)

def sources : Ω.Sub (ι × Unit) := .pi fun i => (X i).source n
def kernels : Ω.Sub (ι × Unit) := .pi fun i => (X i).kernel n
def piTopSubspace : Ω.Sub (ι × Unit) := .pi fun i => (X i).top n
def piLowSubspace : Ω.Sub (ι × Unit) := .pi fun i => (X i).low n

theorem sources_mul : sources (fun i => (X i).mul f) n = sources X n ⊓ (f.source n).pow _ := by rw [Spot.pow_eq_pi]; exact Lin.Sub.pi_inf ..
theorem kernels_mul : kernels (fun i => (X i).mul f) n = kernels X n ⊔ (f.kernel n).pow _ := by rw [Spot.pow_eq_pi]; exact Lin.Sub.pi_sup ..
theorem tops_mul_eq_inf_pow : piTopSubspace (fun i => (X i).mul f) n = piTopSubspace X n ⊓ (f.source n).pow _ := by rw [Spot.pow_eq_pi]; exact Lin.Sub.pi_inf ..

theorem lows_mul_eq_inf_pow : piLowSubspace (fun i => (X i).mul f) n = piLowSubspace X n ⊓ (f.source n).pow _ := by
  simp [Spot.pow_eq_pi, piLowSubspace, ← Lin.Sub.pi_inf, low, inf_right_comm]

theorem inside_low (X : Sheaf V) : Inside V X.low X.source := ⟨fun n => Class.inf _ (X.const n) (X.const_bot n), fun _ => inf_le_left⟩
theorem inside_tops_sources : Inside V (piTopSubspace X) (sources X) := .pi fun i => ⟨(X i).const_top, (X i).le⟩
theorem inside_lows_sources : Inside V (piLowSubspace X) (sources X) := .pi fun i => (X i).inside_low

variable {X}

theorem on_sums (h : ∀ i n, (X i).sites n ⊆ R n) : On (R n) (sources X n) ∧ On (R n) (kernels X n) ∧ On (R n) (piTopSubspace X n) ∧ On (R n) (piLowSubspace X n) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Class.pi _ fun i => On.mono ?_ (h i n)
  exacts [(X i).on_source n, (X i).on_kernel n, (X i).on_top n, Class.inf _ ((X i).on_source n) ((X i).on_bot n)]

theorem carries {p : ℕ → β → ι → Ω.Map Unit Unit} (m : ∀ b i, (X i).Maps (X' b) R (p · b i)) :
    Carries V (fun n => .matrix (p n)) (sources X) (kernels X) (sources X') (kernels X') :=
  have h {n} {N : ι → Ω.Sub Unit} {P} (l : ∀ b i, (p n b i).image (N i) ≤ P b) : (Lin.Map.matrix (p n)).image (.pi N) ≤ .pi P :=
    Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 <| Lin.Sub.mem_pi.2 fun b => by
      simpa [Finset.sum_fn] using sum_mem (t := .univ) fun i _ => l b i (Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_pi.1 m i, rfl⟩)
  ⟨fun n => .matrix fun b i => (m b i).const n, fun n => h fun b i => (m b i).source n, fun n => h fun b i => (m b i).kernel n⟩

end Sheaf

theorem Copy.Off.on (o : f.Off R) (n) : On (R n)ᶜ (f.source n) ∧ On (R n)ᶜ (f.kernel n) :=
  ⟨On.mono (f.on_source n) (o.disjoint n).subset_compl_left, On.mono (f.on_kernel n) (o.disjoint n).subset_compl_left⟩

namespace Spot

open Sheaf

variable (s : Spot V α ι β) {K : ℕ → Ω.Sub (β × Unit)} (n : ℕ)

def cycles (K : ℕ → Ω.Sub (β × Unit)) (n : ℕ) : Ω.Sub (ι × Unit) := piTopSubspace s.X n ⊓ (Lin.Map.matrix (s.g n)).preimage (piLowSubspace s.X₁ n ⊔ K n)

def count (𝓕 : Family V) (κ : ℕ → ℝ) (Y : ℕ → Sys Ω := 1) : ℝ :=
  𝓕.dimOf κ s.graph (fun n => (kernels s.X n).prod (kernels s.X₁ n)) Y - 𝓕.dimOf κ (fun n => (s.graph n).map .snd) (kernels s.X₁) Y

theorem acyclic_def : s.Acyclic 𝓕 κ Y ↔ s.count 𝓕 κ Y ≤ 𝓕.dimOf κ s.boundaries (kernels s.X) Y := sub_le_iff_le_add.symm

theorem boundaries_eq : s.boundaries = (fun n => (Lin.Map.matrix (s.p n)).image (piTopSubspace s.X₀ n)) ⊔ piLowSubspace s.X := rfl

theorem graph_eq : s.graph = (fun n => (Lin.Map.pair 1 (.matrix (s.g n))).image (piTopSubspace s.X n)) ⊔ fun n => (s.boundaries n).prod (piLowSubspace s.X₁ n) := by
  have h (g : Ω.Map (ι × Unit) (β × Unit)) (X) : g.graph ⊓ .prod X ⊤ = (Lin.Map.pair 1 g).image X := by
    ext x; rw [← Sum.elim_comp_inl_inr x]; simp [-Sum.elim_comp_inl_inr, Lin.Map.mem_graph, Sum.elim_eq_iff, Function.comp_def, and_comm]
  exact funext fun n => congrArg (· ⊔ _) (h ..)

theorem fibre_eq (K) : (s.graph n ⊓ (K n).comap .snd).map .fst = s.cycles K n ⊔ s.boundaries n := by
  simp only [graph_eq, cycles, Pi.sup_apply]; generalize Lin.Map.matrix (s.g n) = g
  refine le_antisymm ?_ (sup_le (fun x m => ?_) fun x m => ?_)
  · rintro _ ⟨_, ⟨m, k⟩, rfl⟩
    obtain ⟨_, a, y, b, rfl⟩ := Lin.Sub.mem_sup.1 m
    obtain ⟨x, t, rfl⟩ := Lin.Map.mem_image.1 a
    exact Lin.Sub.mem_sup.2 ⟨x, ⟨t, Lin.Map.mem_preimage.2 (Lin.Sub.mem_sup.2 ⟨_, neg_mem (mem_prod.1 b).2, _, k, by ext; simp⟩)⟩, _, (mem_prod.1 b).1, by ext; simp⟩
  · obtain ⟨y, a, z, b, e⟩ := Lin.Sub.mem_sup.1 (Lin.Map.mem_preimage.1 m.2)
    exact ⟨Sum.elim x z, ⟨Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨x, m.1, rfl⟩, Sum.elim 0 (-y), mem_prod.2 ⟨zero_mem _, neg_mem a⟩,
      by ext (_ | _) <;> simp [← e]⟩, by simpa⟩, by simp⟩
  · exact ⟨Sum.elim x 0, ⟨SetLike.le_def.1 le_sup_right (mem_prod.2 ⟨m, zero_mem (piLowSubspace s.X₁ n)⟩), by simpa using! zero_mem (K n)⟩, by simp⟩

theorem inside_boundaries : Inside V s.boundaries (sources s.X) := ((inside_tops_sources _).image (carries s.maps₀)).sup (inside_lows_sources _)

theorem inside_graph : Inside V s.graph fun n => (sources s.X n).prod (sources s.X₁ n) :=
  s.graph_eq ▸ ((inside_tops_sources _).image (carries s.maps₁).graph).sup (s.inside_boundaries.prod (inside_lows_sources _))

theorem inside_cycles (k : ∀ n, V.const (K n)) : Inside V (s.cycles K) (sources s.X) :=
  (inside_tops_sources _).inf fun n => ((carries s.maps₁).const n).preimage (Class.sup _ ((inside_lows_sources _).const n) (k n))

theorem cycles_inf (K) : s.cycles (sources s.X₁ ⊓ K) = s.cycles K := funext fun n => by
  rw [cycles, Pi.inf_apply, sup_comm, inf_sup_assoc_of_le _ ((inside_lows_sources _).le n), Lin.Map.preimage_inf, ← inf_assoc,
    inf_eq_left.2 (Lin.Map.image_le_iff.1 (((inside_tops_sources _).image (carries s.maps₁)).le n)), sup_comm]; rfl

theorem on_p : (On (s.sites n)).HasMap (.matrix (s.p n)) := .matrix fun i a => (s.maps₀ i a).on n
theorem on_g : (On (s.sites n)).HasMap (.matrix (s.g n)) := .matrix fun i a => (s.maps₁ i a).on n

theorem on_boundaries : On (s.sites n) (s.boundaries n) := Class.sup _ ((s.on_p n).image (on_sums n s.sites₀).2.2.1) (on_sums n s.sites_le).2.2.2

theorem on_graph : On (s.sites n) (s.graph n) :=
  Class.sup _ (Class.inf _ (s.on_g n) (Class.prod _ (on_sums n s.sites_le).2.2.1 (Class.top _))) (Class.prod _ (s.on_boundaries n) (on_sums n s.sites₁).2.2.2)

variable {s n} in
theorem on_cycles {S} (l : s.sites n ⊆ S) (k : On S (K n)) : On S (s.cycles K n) := Class.inf _ (On.mono (on_sums n s.sites_le).2.2.1 l) <|
  Class.HasMap.preimage (On.mono (s.on_g n) l) (Class.sup _ (On.mono (on_sums n s.sites₁).2.2.2 l) k)

variable {s} (o : f.Off s.sites)

theorem boundaries_mul : (s.mul f o).boundaries = fun n => s.boundaries n ⊓ (f.source n).pow _ := funext fun n => by
  have a := (on_sums n s.sites₀).2.2.1; have p := (o.on n).1
  simp only [boundaries_eq, mul, Pi.sup_apply, tops_mul_eq_inf_pow, lows_mul_eq_inf_pow, image_inf_pow (s.on_p n) a p]
  exact (sup_inf_pow (On.indep_compl ((s.on_p n).image a) p) (On.indep_compl (on_sums n s.sites_le).2.2.2 p)).symm

theorem graph_mul : (s.mul f o).graph = fun n => s.graph n ⊓ (f.source n).pow _ := funext fun n => by
  have a := (on_sums n s.sites_le).2.2.1; have p := (o.on n).1; have g := Class.HasMap.one.pair (s.on_g n)
  rw [graph_eq, boundaries_mul, graph_eq]; simp only [mul, Pi.sup_apply, tops_mul_eq_inf_pow, lows_mul_eq_inf_pow, image_inf_pow g a p, Lin.Sub.prod_inf, ← pow_sum]
  exact (sup_inf_pow (On.indep_compl (g.image a) p) (On.indep_compl (Class.prod _ (s.on_boundaries n) (on_sums n s.sites₁).2.2.2) p)).symm

variable {n} in
theorem cycles_mul {S} (l : s.sites n ⊆ S) (k : On S (K n)) (p : On Sᶜ (f.source n)) :
    s.cycles K n ⊓ (f.source n).pow _ ≤ (s.mul f o).cycles (fun n => K n ⊓ (f.source n).pow _) n := by
  conv_rhs => simp only [cycles, mul, tops_mul_eq_inf_pow, lows_mul_eq_inf_pow]
  refine le_inf (inf_le_inf_right _ inf_le_left) (Lin.Map.image_le_iff.1 ?_)
  rw [image_inf_pow (On.mono (s.on_g n) l) (on_cycles l k) p, ← sup_inf_pow (On.indep_compl (On.mono (on_sums n s.sites₁).2.2.2 l) p) (On.indep_compl k p)]
  exact inf_le_inf_right _ (Lin.Map.image_le_iff.2 inf_le_right)

variable [Complete Ω]

theorem dimOf_mul {N : ℕ → Ω.Sub (ι × Unit)} (r : f.Off R) (l : ∀ n, s.sites n ⊆ R n) (h : ∀ n, On (R n) (N n)) :
    𝓕.dimOf (κ * f.rank) (fun n => N n ⊓ (f.source n).pow _) (kernels (s.mul f o).X) Y = 𝓕.dimOf κ N (kernels s.X) (f.sys * Y) := by
  rw [← Family.dimOf_mul r h fun n => On.mono (on_sums n s.sites_le).2.1 (l n)]; simp only [← kernels_mul]; rfl

theorem count_mul : (s.mul f o).count 𝓕 (κ * f.rank) Y = s.count 𝓕 κ (f.sys * Y) := by
  have a (n) := (on_sums n s.sites₁).2.1
  rw [count, count, ← Family.dimOf_mul o s.on_graph fun n => Class.prod _ (on_sums n s.sites_le).2.1 (a n),
    ← Family.dimOf_mul o (fun n => Class.map _ (s.on_graph n)) a, graph_mul]
  simp only [map_inf_pow (On.indep_compl (s.on_graph _) (o.on _).1), pow_sum (Q := f.kernel _), ← Lin.Sub.prod_sup, ← kernels_mul]; rfl

theorem acyclic_mul : (s.mul f o).Acyclic 𝓕 (κ * f.rank) Y ↔ s.Acyclic 𝓕 κ (f.sys * Y) := by
  rw [acyclic_def, acyclic_def, count_mul, boundaries_mul, dimOf_mul o o (fun _ => le_rfl) s.on_boundaries]

variable (t : 𝓕.Tempered κ (sources s.X) (kernels s.X)) (t₁ : 𝓕.Tempered κ (sources s.X₁) (kernels s.X₁))
include t t₁

theorem count_congr (e : 𝓕.Equivalent Y Y') : s.count 𝓕 κ Y = s.count 𝓕 κ Y' := by
  rw [count, count, ((t.prod t₁).part s.inside_graph).dimOf_congr e]
  simpa using (t₁.part (s.inside_graph.image (Carries.snd (A := ⊥) (B := ⊥)))).dimOf_congr e

theorem dimOf_cycles_le (k : ∀ n, V.const (K n)) (z : 𝓕.Little κ fun n => exc (K n) (kernels s.X₁ n)) (y : 𝓕.Mild Y) :
    𝓕.dimOf κ (s.cycles K ⊔ s.boundaries) (kernels s.X) Y ≤ s.count 𝓕 κ Y := by
  have c := s.inside_graph.inf fun n => Class.comap _ (f := .snd) (k n)
  have a := (t.prod t₁).dimOf_image_add_le y t₁ .snd s.inside_graph ⟨c.const, fun _ => inf_le_left⟩ <|
    z.mono fun n => by gcongr; simp [Lin.Sub.map_inf_comap]
  have b := ((t.prod t₁).part c).dimOf_image_le y (f := fun _ => .ofMat .fst) (fun _ => Class.HasMap.ofMat _) t.kernel fun n =>
    (Lin.Map.image_mono _ inf_le_right).trans (by simp)
  simp only [Lin.Map.image_ofMat, Pi.inf_apply, fibre_eq] at a b
  exact b.trans (le_sub_iff_add_le'.2 a)

omit t t₁ in
theorem acyclic_congr (t : ∀ i, 𝓕.Tempered κ (s.all i).source (s.all i).kernel) (e : 𝓕.Equivalent Y Y') : s.Acyclic 𝓕 κ Y ↔ s.Acyclic 𝓕 κ Y' := by
  obtain h | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (ι ⊕ β)
  · obtain ⟨_, _⟩ := isEmpty_sum.1 h
    have z {γ} [Finite γ] [IsEmpty γ] (N A : Ω.Sub γ) : exc N A = 0 := excess_eq_zero₂.2 fun x _ => Subsingleton.elim 0 x ▸ zero_mem A
    simp [Acyclic, dimOf, hullOf, rawWith, rawHull, z]
  have a : 𝓕.Tempered κ (sources s.X) (kernels s.X) := .pi (t (.inr i)).pos fun i => t (.inr (.inl i))
  rw [acyclic_def, acyclic_def, count_congr a (.pi a.pos fun i => t (.inr (.inr i))) e, (a.part s.inside_boundaries).dimOf_congr e]

end Spot

end

end SteinbergRankThree.Hodge
