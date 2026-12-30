import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LeafwiseExact

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset Family Picard.Modules Picard.Modules.Flat

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {κ : ℕ → ℝ} {Y Y' L L' : ℕ → Sys Ω} {Q R : ℕ → Set Site} {f g : Copy V}

theorem image_minimiser_le {k : SubField Ω} {f : Ω.Map Unit Unit} {N A N' A' Λ} (c : k f.graph) (n : k N) (n' : k N') (l : 0 ≤ Λ) (x : f.image N ≤ N')
    (y : f.image A ≤ A') : f.image (minimiser k Λ N A) ≤ minimiser k Λ N' A' := by
  have a := isMinimiser n l A; have b := isMinimiser n' l A'
  have i := sup_le ((f.image_mono a.le).trans x) b.le
  refine le_sup_left.trans (isMinimiser_of_le n' l (Class.sup _ (show k (f.image _) from Class.relImage _ c a.mem) b.mem) i ?_).le_minimiser
  have := a.mul_exc_sup_le_exc (X := f.preimage (minimiser k Λ N' A')) (Class.relPreimage _ c b.mem)
  grw [← excess_mono₃ le_rfl (sup_le (Lin.Map.image_le_iff.1 (y.trans le_sup_right)) (f.gc.monotone_u le_sup_left)), Riemann.excess_preimage₆,
    Riemann.excess_preimage₆] at this
  rw [b.eq, excess_of_ge₂ i, excess_of_ge₂ b.le]
  simp only [exc, sup_assoc] at this ⊢; linarith

theorem Sheaf.mul_right_comm (X : Sheaf V) (f g : Copy V) : (X.mul f).mul g = (X.mul g).mul f := by
  simp only [mul_mul, ← Copy.mul_def, mul_comm]

theorem Copy.Off.union (o : f.Off Q) (d : ∀ n, Disjoint (R n) (f.sites n)) : f.Off fun n => Q n ∪ R n := ⟨o.pos, fun n => (o.disjoint n).union_left (d n)⟩

theorem Family.Over.equivalent (y : 𝓕.Over Y) (e : ∀ᶠ n in 𝓕.𝒰, Y' n = Y n) : 𝓕.Equivalent Y' Y :=
  ⟨y.congr (e.mono fun _ => .symm), y, fun _ _ => congrFun (hull_congr (e.mono fun _ e => congrArg _ e)) _⟩

theorem Family.Over.exists_off (y : 𝓕.Over Y) (c : ∀ n, (Q n).Countable) : ∃ f : Copy V, f.Off Q ∧ ∀ᶠ n in 𝓕.𝒰, f.sys n = Y n := by
  have (n : ℕ) : ∃ X : Sys Ω, X.Over V.const V.field ∧ ((Y n).Over V.const V.field → X = Y n) :=
    (em _).elim (fun h => ⟨_, h, fun _ => rfl⟩) fun h => ⟨1, V.width_over V.width_one, (h · |>.elim)⟩
  choose X o k using this
  choose N A T t d a b e using fun n => (X n).exists_off (c n)
  simp only [← e, Sys.over_sys, forall_and] at o
  exact ⟨⟨N, A, T, t, o.1, o.2.1, a, b⟩, ⟨o.2.2, d⟩, y.mono fun n h => (e n).trans (k n h)⟩

variable (V) in
structure Setting where
  copy : Copy V
  (ω price : ℕ → ℝ)
  pos (n) : 0 < ω n
  nonneg (n) : 0 ≤ price n

namespace Setting

variable (s : Setting V) (X : Sheaf V)

def null (n : ℕ) : Ω.Sub Unit := minimiser V.const (s.price n) ((X.mul s.copy).source n) ((X.mul s.copy).kernel n)

def top (n : ℕ) (X : Sheaf V) : Ω.Sub Unit := (X.mul s.copy).top n

def bot (n : ℕ) (X : Sheaf V) : Ω.Sub Unit := (X.mul s.copy).low n ⊔ s.null X n

variable (κ) in
def unit : ℕ → ℝ := s.ω * (κ * s.copy.rank)

variable (𝓕 κ) in
def Suits : Prop := (X.mul s.copy).Realised 𝓕 (κ * s.copy.rank) s.ω (s.null X)

variable {s X}

theorem Suits.unit_pos (r : s.Suits 𝓕 κ X) (n) : 0 < s.unit κ n := mul_pos (s.pos n) (r.tempered.pos n)

theorem Suits.swap (r : s.Suits 𝓕 (κ * f.rank) (X.mul f)) : ((X.mul s.copy).mul f).Realised 𝓕 (κ * s.copy.rank * f.rank) s.ω (s.null (X.mul f)) := by
  rwa [X.mul_right_comm, mul_right_comm]

theorem _root_.SteinbergRankThree.Hodge.Family.Mild.exists_setting (y : 𝓕.Mild Y) {E : Type} [Countable E] {X : E → Sheaf V} {κ : E → ℕ → ℝ}
    (t : ∀ e, 𝓕.Tempered (κ e) (X e).source (X e).kernel) (c : ∀ n, (Q n).Countable) :
    ∃ s : Setting V, s.copy.Off Q ∧ 𝓕.Equivalent s.copy.sys Y ∧ ∀ e, s.Suits 𝓕 (κ e) (X e) := by
  replace c (n) := (c n).union (Set.countable_iUnion fun e => (X e).countable n)
  obtain ⟨f, o, e⟩ := y.over.exists_off c
  replace e := y.over.equivalent e
  have l (e n) : (X e).sites n ⊆ Q n ∪ ⋃ e, (X e).sites n := fun _ m => .inr (Set.mem_iUnion_of_mem e m)
  replace t (i) := (t i).mul (o.mono (l i)) (e.symm.mild y)
  obtain ⟨k, h, z⟩ := ((eventually_bind.1 (𝓕.bases_isBase.and (eventually_countable_forall.2 fun i => ((X i).mul f).eventually_realised (t i)))).and
    𝓕.slow_width_pos).exists
  obtain ⟨T, m, h⟩ := eventually_pads.1 h
  choose p m x q using fun n => have := V.pads_neBot (z n); (Eventually.and (m n) (V.pad_over (z n))).exists
  obtain ⟨b, h⟩ := h p (.of_forall m)
  obtain ⟨g, d, k⟩ := b.over.exists_off fun n => (c n).union (f.countable n)
  have j := (b.over.equivalent k).trans b.null.equivalent
  have a := d.mono fun _ => Set.subset_union_right
  have u (i) : g.Off ((X i).mul f).sites := d.mono fun n => Set.union_subset_union_left _ (l i n)
  replace h (i) := h i g (u i) k
  replace q (n) := mul_pos (q n) (pow_pos (𝓕.unit_pos n) 2)
  obtain ⟨Λ, r⟩ := (eventually_countable_forall.2 fun i => (h i).1.slow_relations ((t i).mul (u i) (j.symm.mild .one)) q).exists
  refine ⟨⟨f.mul g, _, _, q, fun n => mul_nonneg (q n).le (Λ n).cast_nonneg⟩,
    (o.mul (d.mono fun _ => Set.subset_union_left) a).mono fun _ => Set.subset_union_left, ?_, fun i => ?_⟩
  · simpa only [a.sys_mul, mul_one] using (e.symm.mul j.symm y .one).symm
  · unfold Suits null
    simp only [← Sheaf.mul_mul, a.rank_mul, ← mul_assoc]; exact (h i).2 _ (r i)

variable (s)

theorem image_le {X' : Sheaf V} {n t R} (m : t ∈ X.homs X' n) (o : On R t.graph) (d : Disjoint R (s.copy.sites n)) :
    t.image (s.top n X) ≤ s.top n X' ∧ t.image (s.bot n X) ≤ s.bot n X' :=
  have ⟨c, a, k, b, z⟩ := Sheaf.mem_homs.1 (Sheaf.mem_homs_mul m o d)
  ⟨b, (Lin.Map.image_sup ..).trans_le (sup_le_sup (image_inf_le a z) (image_minimiser_le c (Copy.const ..) (Copy.const ..) (s.nonneg n) a k))⟩

theorem exact_iff [IsRich Ω] {h} {X : Graded V h} (o : s.copy.Off X.sites) (r : ∀ a ≤ h, s.Suits 𝓕 κ (X.term a)) : X.spot.Acyclic 𝓕 κ s.copy.sys ↔
    ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Exact (X.op n) (fun a => s.top n (X.term a)) (fun a => s.bot n (X.term a)) (ε * s.unit κ n) := by
  rw [← mul_one s.copy.sys, ← X.acyclic_mul o]
  exact (X.mul _ o).acyclic_iff (fun a l => ⟨fun _ => rfl, _, r a l, fun _ => rfl⟩) s.pos

variable {α ι β : Type} [Fintype α] [Fintype ι] [Fintype β] (x : Spot V α ι β)

def kernelImageRank (F F' : Sheaf V → Sheaf V) (t : ℕ → Ω.Map Unit Unit) (n : ℕ) : ℝ :=
  Flat.kernelImageRank (x.g n) (x.p n) (t n) (fun i => s.top n (F (x.X i))) (fun i => s.bot n (F (x.X₁ i))) (fun i => s.top n (F' (x.X₀ i)))
    fun i => s.bot n (F' (x.X i))

variable {x} (o : s.copy.Off x.sites) (r : ∀ i, s.Suits 𝓕 κ (x.all i))

def real : (x.mul _ o).Real 𝓕 (κ * s.copy.rank) s.ω := ⟨_, _, fun i => ⟨_, r (.inl i)⟩, fun i => r (.inr (.inl i)), fun i => r (.inr (.inr i))⟩

def realMul (d) (r : ∀ i, s.Suits 𝓕 (κ * f.rank) ((x.all i).mul f)) : ((x.mul _ o).mul f d).Real 𝓕 (κ * s.copy.rank * f.rank) s.ω :=
  ⟨_, _, fun i => ⟨_, (r (.inl i)).swap⟩, fun i => (r (.inr (.inl i))).swap, fun i => (r (.inr (.inr i))).swap⟩

theorem kernelImageRank_eq (d₀ d) (r₀ : ∀ i, s.Suits 𝓕 (κ * f.rank) ((x.all i).mul f)) (r₁ : ∀ i, s.Suits 𝓕 (κ * g.rank) ((x.all i).mul g)) (t) :
    s.kernelImageRank x (·.mul f) (·.mul g) t = (s.realMul o d₀ r₀).kernelImageRank (s.realMul o d r₁) t := by
  unfold kernelImageRank; simp only [top, bot, Sheaf.mul_right_comm _ _ s.copy]; rfl

variable (p : ∀ n, 0 < κ n)
include o r p

theorem acyclic_iff : x.Acyclic 𝓕 κ s.copy.sys ↔ 𝓕.Little (s.unit κ) (s.kernelImageRank x id id 1) := by
  rw [← mul_one s.copy.sys, ← Spot.acyclic_mul o]
  exact (s.real o r).acyclic_iff (fun n => mul_pos (p n) (o.pos n)) s.pos

variable (d : g.Off fun n => x.sites n ∪ s.copy.sites n) (r₁ : ∀ i, s.Suits 𝓕 (κ * g.rank) ((x.all i).mul g)) (l : 𝓕.Mild L) (l' : 𝓕.Mild L')
  (e : 𝓕.Equivalent (L * L') g.sys) (h : ∀ η > 0, ∃ q, 𝓕.IsProductOfWidth η q ∧ x.Acyclic 𝓕 κ (s.copy.sys * (L' * q)))
include d r₁ l l' e h

theorem kills {t : ℕ → Ω.Map Unit Unit} (d₀ : f.Off fun n => x.sites n ∪ s.copy.sites n) (null : 𝓕.Null f.sys) (rank : f.rank = g.rank)
    (r₀ : ∀ i, s.Suits 𝓕 (κ * f.rank) ((x.all i).mul f))
    (m : ∀ n, V.const (t n).graph ∧ On (g.sites n) (t n).graph ∧ (t n).image (f.source n) ≤ g.source n ∧ (t n).image (f.kernel n) ≤ g.kernel n) :
    𝓕.Little (s.unit (κ * g.rank)) (s.kernelImageRank x (·.mul f) (·.mul g) t) := by
  rw [unit, mul_right_comm, s.kernelImageRank_eq o d₀ d r₀ r₁]
  exact (s.real o r).kills (fun n => mul_pos (p n) (o.pos n)) s.pos (s.realMul o d r₁) l l' e (by simpa only [Spot.acyclic_mul] using h) null rank
    (s.realMul o d₀ r₀) fun n => (m n).imp_right (.imp_left (On.mono · (d.disjoint n).subset_compl_left))

theorem generates [IsEmpty β] : 𝓕.Little (s.unit (κ * g.rank)) (s.kernelImageRank x (·.mul g) (·.mul g) 1) := by
  rw [unit, mul_right_comm, s.kernelImageRank_eq o d d r₁ r₁]
  exact (s.real o r).generates (fun n => mul_pos (p n) (o.pos n)) s.pos (s.realMul o d r₁) l l' e (by simpa only [Spot.acyclic_mul] using h)

end Setting

end

end SteinbergRankThree.Hodge
