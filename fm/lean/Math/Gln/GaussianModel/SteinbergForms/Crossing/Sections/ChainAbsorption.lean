import Gln.GaussianModel.SteinbergForms.Crossing.Sections.CountableGauge
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Asymptotics Filling Lifting Piece
open Filling.Divisor (hodge)
open Cover.Lengths (probe Reads value Index)
variable {K : Lin} [Tensor K] {S U V : Set Site} {Λ : Type} {l : Filter Λ}

theorem dist_edge {C T A R M Q Δ : K.Sub Unit} (c : On (U \ V) C) (t : On (U ∩ V) T) (a : On (U ∩ V) A) (r : On U R) (m : On Uᶜ M) (q : On Uᶜ Q) (d : On (V ∪ Uᶜ) Δ)
    (la : A ≤ T) (lr : R ≤ C ⊓ T) (lq : Q ≤ M) (ld : Δ ≤ M ⊓ T) :
    dist (C ⊓ T ⊓ M ⊓ (Q ⊔ (R ⊓ M ⊔ C ⊓ T ⊓ Δ))) (C ⊓ T ⊓ M ⊓ (Q ⊔ (A ⊔ R))) ≤ dist (Q ⊓ T ⊔ Δ) (Q ⊓ T ⊔ M ⊓ A) := by
  have key {X B Q : K.Sub Unit} (h : (X ⊔ B) ⊓ Q = X ⊓ Q ⊔ B ⊓ Q) : X ⊓ (Q ⊔ B) = X ⊓ Q ⊔ X ⊓ B := by
    have : X ⊓ (Q ⊔ B) ≤ X ⊓ Q ⊔ B := (inf_le_inf_right _ (le_sup_left (b := B))).trans (by rw [← inf_sup_assoc_of_le _ le_sup_right, h]; simp [le_sup_of_le_right])
    exact le_antisymm ((le_inf this inf_le_left).trans (by rw [sup_inf_assoc_of_le _ inf_le_left, inf_comm B])) le_inf_sup
  have out {X} (o : On (V ∪ Uᶜ) X) : C ⊓ (Q ⊓ T ⊔ X) = C ⊓ T ⊓ Q ⊔ C ⊓ X := by
    rw [Indep.inf_sup (On.indep_compl c (by sites)) (On.indep_compl c (by sites)), inf_comm Q, inf_assoc]
  have x : C ⊓ T ⊓ M ⊓ (Q ⊔ (R ⊓ M ⊔ C ⊓ T ⊓ Δ)) = R ⊓ M ⊔ C ⊓ (Q ⊓ T ⊔ Δ) := by
    rw [← inf_sup_assoc_of_le _ (sup_le (inf_le_inf_right _ lr) (inf_le_inf_left _ (ld.trans inf_le_left))), out d, inf_assoc _ M, inf_eq_right.2 lq, inf_assoc C T Δ,
      inf_eq_right.2 (ld.trans inf_le_right), sup_left_comm]
  have y : C ⊓ T ⊓ M ⊓ (Q ⊔ (A ⊔ R)) = R ⊓ M ⊔ C ⊓ (Q ⊓ T ⊔ M ⊓ A) := by
    have i {X Z : K.Sub Unit} (z : On Uᶜ Z) (o : On U X) := On.indep_compl o z
    rw [inf_right_comm, key (Indep.sup_inf (i q (by sites)) (i q (by sites))), sup_inf_assoc_of_le _ (inf_le_right.trans lq), ← inf_sup_assoc_of_le _ lr, inf_assoc C T A,
      inf_eq_right.2 la, Indep.sup_inf (i m (by sites)) (i m r), out (by sites)]
    ac_rfl
  simp only [x, y, dist_eq_excess_add_excess]
  gcongr ?_ + ?_ <;> grw [excess_sup_sup, excess_self₃, excess_inf_inf, excess_self₃, zero_add, zero_add]

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] [ValuedField K] {Y : Fibre n K} {Z : Y.Pt → Bool} {G : Gauge Y Z S} {u v w : Λ → ℝ} {M N P : Λ → Piece K G.sides}

variable (l u v M N) in
structure Reduces : Prop where
  rank {a x} : Tendsto (fun j => rk ((N j).V a) / v j) l (𝓝 x) → Tendsto (fun j => rk ((M j).V a) / u j) l (𝓝 x)
  number {W ν} {F : Nets.Functional G.sides ν W} : Regular (S := fun _ => G.sides) l u M → F.IsLong → Regular (S := fun _ => G.sides) l v N ∧
    ∀ {x}, Tendsto (fun j => (N j).number F / v j) l (𝓝 x) → Tendsto (fun j => (M j).number F / u j) l (𝓝 x)

theorem Reduces.trans (h : Reduces l u v M N) (k : Reduces l v w N P) : Reduces l u w M P :=
  ⟨fun t => h.rank (k.rank t), fun r long => have ⟨r, t⟩ := h.number r long; (k.number r long).imp_right fun s _ k => t (s k)⟩

theorem Scaled.reduces (h : Scaled l w v M N) (t : Tendsto (fun j => w j / u j) l (𝓝 1)) : Reduces l u v M N := by
  have ne := (t.eventually_ne one_ne_zero).mono fun _ => div_ne_zero_iff.1
  have reg (r : Regular (S := fun _ => G.sides) l u M) : Regular (S := fun _ => G.sides) l w M := fun W =>
    (r W).trans_isBigO (isBigO_of_div_tendsto_nhds_of_ne_zero t one_ne_zero)
  have key {f g : Λ → ℝ} {x} (h : Tendsto (fun j => f j / w j - g j) l (𝓝 0)) (s : Tendsto g l (𝓝 x)) : Tendsto (fun j => f j / u j) l (𝓝 x) := by
    have := (h.add s).mul t
    simp only [sub_add_cancel, zero_add, mul_one] at this
    exact this.congr' (ne.mono fun j h => div_mul_div_cancel₀ h.1)
  exact ⟨key (h.rank _), fun r long => ⟨h.regular (reg r) long, key (h.number (reg r) long)⟩⟩

theorem reduces_of_like (h : Like (S := fun _ => G.sides) l u M N) (pos : ∀ j, 0 < u j) : Reduces l u u M N :=
  (Scaled.of_like h).reduces (tendsto_const_nhds.congr fun j => (div_self (pos j).ne').symm)

theorem dist_within {X B B' : K.Sub Unit} (o : On Y.sitesᶜ X) (D s a) :
    dist (top Y D X a ⊓ within Y D s B a) (top Y D X a ⊓ within Y D s B' a) ≤ Nat.card (Index Y s) * dist (X ⊓ B) (X ⊓ B') := by
  have e (B) : top Y D X a ⊓ within Y D s B a = top Y D X a ⊓ within Y D s (X ⊓ B) a := by
    rw [within, within, Lin.Sub.pow_inf, Lin.Map.preimage_inf, ← inf_assoc, inf_eq_left (a := top Y D X a) (b := Lin.Map.preimage _ (X.pow _)) |>.2
      (inf_le_right.trans (Lin.Map.image_le_iff.1 (Twigs.image_pow_le (On.indep_compl (Cover.Lengths.on_sites_testObject ..) o))))]
  rw [e B, e B', dist_eq_excess_add_excess, dist_eq_excess_add_excess, mul_add]
  gcongr ?_ + ?_ <;> grw [excess_inf_inf, excess_self₃, Lin.Map.excess_preimage_le₄, excess_pow, zero_add]

variable (Y S) in
structure Chain where
  N : ℕ → K.Sub Unit
  (U V : ℕ → Set Site)
  sub (r) : V r ⊆ U r ∧ U r ⊆ U (r + 1) ∧ U r ⊆ S \ Y.sites
  off (r) : Disjoint (U r) (V (r + 1))
  on (r) : On (V r) (N r)

namespace Chain
variable (c : Chain S Y)

def source : ℕ → K.Sub Unit | 0 => ⊤ | r + 1 => source r ⊓ c.N r

theorem on_source (r) : On (c.U r \ c.V r) (c.source r) := by
  induction r with
  | zero => exact Class.top _
  | succ r h => have := c.on r; have ⟨_, _, _⟩ := c.sub r; have := c.off r; rw [source]; sites

theorem on_top (r) : On (c.U r) (c.source (r + 1)) := Class.inf _ (On.mono (c.on_source r) Set.sdiff_subset) (On.mono (c.on r) (c.sub r).1)

structure Links where
  A : ℕ → Y.Pt → K.Sub Unit
  Δ : ℕ → K.Sub Unit
  first : K.Sub Unit
  reads (r) : Reads Y (A r) (value Y (A r))
  kernel (r y) : A r y ≤ c.N r ∧ On (c.V r) (A r y)
  diagonal (r) : Δ r ≤ c.N (r + 1) ⊓ c.N r ∧ On (c.V (r + 1) ∪ c.V r) (Δ r)
  valid : first ≤ c.N 0 ∧ On (c.U 0) first

namespace Links
variable {c} (x : c.Links)

def rel : ℕ → K.Sub Unit | 0 => x.first | r + 1 => rel r ⊓ c.N (r + 1) ⊔ c.source (r + 1) ⊓ x.Δ r

theorem rel_valid (r) : x.rel r ≤ c.source (r + 1) ∧ On (c.U r) (x.rel r) := by
  induction r with
  | zero => exact x.valid.imp_left (le_inf le_top)
  | succ r h =>
    refine ⟨sup_le (inf_le_inf_right _ h.1) (inf_le_inf_left _ ((x.diagonal r).1.trans inf_le_left)), ?_⟩
    have := c.on (r + 1); have ⟨_, _, _⟩ := c.sub r; have := (c.sub (r + 1)).1; have := h.2; have := c.on_top r; have := (x.diagonal r).2; rw [rel]; sites

theorem reads_rel (r) : Reads Y (fun y => x.A r y ⊔ x.rel r) (value Y (x.A r) ⊔ x.rel r) :=
  (x.reads r).sup (.const (On.mono (x.rel_valid r).2 ((c.sub r).2.2.trans (Set.sdiff_subset_compl ..))))

theorem on_family (r y) : On (c.U r) (x.A r y ⊔ x.rel r) := Class.sup _ (On.mono (x.kernel r y).2 (c.sub r).1) (x.rel_valid r).2

variable (G) in
abbrev IsQuot (D s r) := Sections.IsQuot G D (top Y D (c.source (r + 1))) (within Y D s (value Y (x.A r) ⊔ x.rel r))

variable (G) in
theorem exists_isQuot (D s r) : ∃ Q, x.IsQuot G D s r Q :=
  have st := stable_top G D (On.mono (c.on_top r) (c.sub r).2.2)
  Sections.exists_isQuot G st (stable_within G st (x.reads_rel r) fun y => On.mono (x.on_family r y) ((c.sub r).2.2.trans Set.sdiff_subset))

def Close (r : ℕ) (ε : ℝ) : Prop := ∀ y, dist (x.A (r + 1) y ⊓ c.N r ⊔ x.Δ r) (x.A (r + 1) y ⊓ c.N r ⊔ c.N (r + 1) ⊓ x.A r y) ≤ ε

theorem Close.dist_le {x : c.Links} {r ε} (h : x.Close r ε) : dist (c.source (r + 2) ⊓ (value Y (x.A (r + 1)) ⊔ x.rel (r + 1)))
    (c.source (r + 2) ⊓ (value Y (x.A (r + 1)) ⊔ (value Y (x.A r) ⊔ x.rel r))) ≤ ε := by
  have t := Reads.const (Y := Y) (On.mono (c.on_top (r + 1)) ((c.sub _).2.2.trans (Set.sdiff_subset_compl ..)))
  have a := Set.subset_inter (c.sub r).1 le_rfl
  have b := (c.off r).subset_compl_left
  rw [(t.inf (x.reads_rel _)).dist_eq (t.inf ((x.reads _).sup (x.reads_rel r)))]
  exact Weight.le_const _ fun y => (dist_edge (c.on_source r) (On.mono (c.on r) a) (On.mono (x.kernel r y).2 a) (x.rel_valid r).2 (On.mono (c.on _) b) (On.mono (x.kernel _ y).2 b)
    (On.mono (x.diagonal r).2 (by grind)) (x.kernel r y).1 (x.rel_valid r).1 (x.kernel _ y).1 (x.diagonal r).1).trans (h y)

end Links

theorem reduces (x : Λ → c.Links) {D : ℕ → Filling.Divisor n} {s : Λ → _} {W : Λ → ℕ} {ε : Λ → ℝ} {u : ℕ → Λ → ℝ} (big : Tendsto W l atTop) (small : Tendsto ε l (𝓝 0))
    (pos : ∀ r j, 0 < u r j) (L : ℕ) (wide : ∀ r < L, ∀ k, n ≤ Divisor.deg (D r) k)
    (close : ∀ r < L, ∀ᶠ j in l, ∃ δ, (x j).Close r δ ∧ Nat.card (Index Y (s j)) * δ ≤ ε j * u (r + 1) j)
    (merge : ∀ r < L, ∀ j, ∃ m : Merging (Sᶜ ∪ c.U r) Y (D (r + 1)) (D r) (s j) (c.N (r + 1)) (value Y ((x j).A (r + 1))) (W j) (ε j * u r j),
      dist (m.k * u (r + 1) j / u r j) 1 ≤ ε j)
    (h : ∀ j, (x j).IsQuot G (D L) (s j) L (M j)) (k : ∀ j, (x j).IsQuot G (D 0) (s j) 0 (P j)) : Reduces l (u L) (u 0) M P := by
  induction L generalizing M with
  | zero => exact reduces_of_like (IsQuot.like h k (by simp)) (pos 0)
  | succ r ih =>
    choose N new using fun j => (x j).exists_isQuot G (D r) (s j) r
    have st := stable_top G (D (r + 1)) (On.mono (c.on_top (r + 1)) (c.sub _).2.2)
    have sub (r) := (c.sub r).2.2.trans Set.sdiff_subset
    choose Q half using fun j => Sections.exists_isQuot G st (stable_within (s := s j) G st (((x j).reads (r + 1)).sup ((x j).reads_rel r)) fun y =>
      Class.sup _ (On.mono ((x j).kernel _ y).2 ((c.sub _).1.trans (sub _))) (On.mono ((x j).on_family r y) (sub r)))
    choose m size using merge r r.lt_succ_self
    have tiny (r) : (fun j => ε j * u r j) =o[l] u r := by simpa using ((isLittleO_one_iff ℝ).2 small).mul_isBigO (isBigO_refl (u r) l)
    refine (reduces_of_like (IsQuot.like h half fun a => ?_) (pos _)).trans (((scaled_of_merging G m big (tiny r) (pos r) (wide r r.lt_succ_self) (liesOn G Set.subset_union_left)
      (by have := (c.sub r).2.2; have := G.le; grind) (On.mono (c.on _) ((c.sub _).1.trans (c.sub _).2.2)) (fun _ => On.mono (c.on_top r) (Set.subset_inter (sub r) Set.subset_union_right))
      (fun j => (x j).reads_rel r) (fun j y => On.inr ((x j).on_family r y)) half new).reduces ?_).trans
        (ih (fun r h => wide r (by omega)) (fun r h => close r (by omega)) (fun r h => merge r (by omega)) new))
    · refine (IsBigO.of_norm_eventuallyLE ((close r r.lt_succ_self).mono fun j ⟨δ, h, le⟩ => (Real.norm_of_nonneg dist_nonneg).trans_le ?_)).trans_isLittleO (tiny _)
      grw [dist_within (On.mono (c.on_top _) ((c.sub _).2.2.trans (Set.sdiff_subset_compl ..))), h.dist_le, le]
    simpa only [inv_div, inv_one, div_div] using (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) size small)).inv₀ one_ne_zero

end Chain
end SteinbergForms.Sections
