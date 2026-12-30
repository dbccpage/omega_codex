import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LineBundleExactness.GradedModule

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset Flat

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {𝓛 : LeafFamily v} {Q R : ℕ → Set Site} {h J : ℕ} {φ : ℕ → Profile G} {κ : ℕ → ℝ} {Y Y' L L' : ℕ → Sys Ω}
  {B : Fin J → LeafSequence 𝓕 𝓛} {X : Graded v.variety h} {c : Fin J} {s : Setting v.variety} {α ι β : Type} [Fintype α] [Fintype ι] [Fintype β]

theorem kernelImageRank_empty (g : Empty → Unit → Ω.Map Unit Unit) (p : Unit → α → _) (Y Z Y' Z') :
    kernelImageRank g p 1 Y Z Y' Z' = exc (Y ()) ((univ.sup fun a => (p () a).image (Y' a)) ⊔ Z' ()) := by
  refine .trans ?_ ((excess_pi₂ Y fun i => (univ.sup fun a => (p i a).image (Y' a)) ⊔ Z' i).trans (Fintype.sum_unique _))
  rw [pi_sup, kernelImageRank]
  congr 1
  · ext; simp
  congr 1; ext x
  simp only [Lin.Map.mem_image, Lin.Sub.mem_pi, mem_finsetSup]
  refine ⟨?_, fun m => ?_⟩
  · rintro ⟨y, m, rfl⟩ i; exact ⟨_, fun a => ⟨_, m a, rfl⟩, by ext; simp⟩
  obtain ⟨y, m, e⟩ := m ()
  choose z m k using m
  exact ⟨fun a => z a.1 a.2, m, funext fun i => by simpa [← k] using congrFun e ()⟩

theorem corner_eq_corner_erase_mul {e : Deg J} (i : e.IsNarrowCorner h c) : corner φ B X univ e = (corner φ B X (univ.erase c) e).mul ((B c).copy φ 0) := by
  rw [corner, mul_partialTwigProduct_erase _ (mem_univ c), i.3]

theorem corner_up {e : Deg J} (i : e.IsNarrowCorner h c) : corner φ B X univ (e.up c) = (corner φ B X (univ.erase c) e).mul ((B c).copy φ 1) := by
  rw [corner, mul_partialTwigProduct _ (mem_univ c), i.3]

namespace Fresh

variable (f : Fresh B X.sites)

theorem maps_word {e e' g} (w : ∀ n, (f.ops n).Word c e e' (g n)) :
    (corner φ B X (univ.erase c) e).Maps (corner φ B X (univ.erase c) e') (fun n => X.sites n ∪ (partialTwigProduct φ B (univ.erase c) 0).sites n) g := .of_mem fun n => by
  replace w := w n
  generalize g n = g at w
  induction w with
  | zero => exact ⟨zero_mem _, ((On _).subring Unit).zero_mem⟩
  | one => exact ⟨Sheaf.one_mem_homs, ((On _).subring Unit).one_mem⟩
  | own i l => exact ⟨f.op_mem_corner_homs l _ _ i n, On.mono (X.on_op ..) Set.subset_union_left⟩
  | @leaf a k j i _ _ z d =>
    have m := mem_erase.2 ⟨d, mem_univ j⟩
    exact ⟨z ▸ f.leaf_mem m (a, k) i n, On.mono (Leaf.on_op ..) fun _ x => .inr ((partialTwigProduct_sites n).ge (Set.mem_biUnion m x))⟩
  | sub _ _ a b => exact ⟨sub_mem a.1 b.1, ((On _).subring Unit).sub_mem a.2 b.2⟩
  | mul _ _ a b => exact ⟨Sheaf.mul_mem_homs a.1 b.1, ((On _).subring Unit).mul_mem a.2 b.2⟩

variable {e : ι → Deg J} {e₁ : β → Deg J} {e₀ : α → Deg J} {g : ℕ → β → ι → Ω.Map Unit Unit} {p : ℕ → ι → α → Ω.Map Unit Unit}
  (a : ∀ n k i, (f.ops n).Word c (e i) (e₁ k) (g n k i)) (b : ∀ n i a, (f.ops n).Word c (e₀ a) (e i) (p n i a))

variable (φ) in
def spot : Spot v.variety α ι β :=
  have l (e n) : (corner φ B X (univ.erase c) e).sites n ⊆ X.sites n ∪ (partialTwigProduct φ B (univ.erase c) 0).sites n := by simp [X.sites_eq, partialTwigProduct_sites]
  ⟨_, _, _, p, g, _, fun i => l (e₀ i), fun i => l (e i), fun i => l (e₁ i), fun i j => f.maps_word (b · i j), fun i j => f.maps_word (a · i j)⟩

variable (t : IsThin S φ) (i : ∀ i, (e i).IsNarrowCorner h c) (i₁ : ∀ i, (e₁ i).IsNarrowCorner h c) (i₀ : ∀ i, (e₀ i).IsNarrowCorner h c) (r : Serves φ κ B X s)

section

include i i₁ i₀ r

theorem suits_spot : ∀ i, s.Suits 𝓕 (κ * ∏ j ∈ univ.erase c, ((B j).copy φ 0).rank) ((f.spot φ a b).all i)
  | .inl j => r.suits _ (i₀ j).1 | .inr (.inl j) => r.suits _ (i j).1 | .inr (.inr j) => r.suits _ (i₁ j).1

include t

omit i i₁ i₀ r in
theorem unit_erase (B : Fin J → LeafSequence 𝓕 𝓛) (κ c d) :
    (κ * ∏ j ∈ univ.erase c, ((B j).copy φ 0).rank) * ((B c).copy φ d).rank = κ * ∏ j, ((B j).copy φ 0).rank := by
  rw [(B c).rank_copy_eq t, mul_assoc, prod_erase_mul _ (fun j => ((B j).copy φ 0).rank) (mem_univ c)]

theorem suits_spot_mul (d j) :
    s.Suits 𝓕 ((κ * ∏ j ∈ univ.erase c, ((B j).copy φ 0).rank) * ((B c).copy φ d).rank) (((f.spot φ a b).all j).mul ((B c).copy φ d)) := by
  obtain ⟨e, i, k⟩ : ∃ e : Deg J, e.IsNarrowCorner h c ∧ (f.spot φ a b).all j = corner φ B X (univ.erase c) e := by
    rcases j with j | j | j; exacts [⟨_, i₀ j, rfl⟩, ⟨_, i j, rfl⟩, ⟨_, i₁ j, rfl⟩]
  have := r.suits univ (e := (e.1, e.2 + Pi.single c d)) i.1
  rw [corner, mul_partialTwigProduct _ (mem_univ c), i.3, zero_add] at this
  rwa [k, unit_erase t]

theorem acyclic_spot (z : (B c).IsBlock) (x : X.Tempered 𝓕 κ) (m : 𝓕.Equivalent s.copy.sys Y) (l : 𝓕.Little (s.unit (κ * ∏ j, ((B j).copy φ 0).rank)) fun n =>
    letI W := pieces φ B X s n; kernelImageRank (g n) (p n) 1 (W.top ∘ e) (W.bot ∘ e₁) (W.top ∘ e₀) (W.bot ∘ e)) :
    (f.spot φ a b).Acyclic 𝓕 (κ * ∏ j ∈ univ.erase c, ((B j).copy φ 0).rank) Y := by
  have o : ((B c).copy φ 0).Off (f.spot φ a b).sites := (B c).off 0 t (f.off_erase _ _ c)
  have q : 𝓕.Equivalent (((B c).copy φ 0).sys * s.copy.sys) Y := mul_comm s.copy.sys _ ▸ (((z.start ▸ (B c).width).null t).equivalent_mul m.left).trans m
  refine (Spot.acyclic_congr ?_ q).1 ((Spot.acyclic_mul o).1 ((s.acyclic_iff ((r.off.union (r.apart_partialTwigProduct _ _)).union (r.apart · c)) ?_ ?_).2 ?_))
  · rintro (j | j | j) <;> refine f.tempered t (x _ ?_) (X.sites_eq _) _ _
    exacts [(i₀ j).1, (i j).1, (i₁ j).1]
  · intro j; have := f.suits_spot_mul a b t i i₁ i₀ r 0 j; rcases j with j | j | j <;> exact this
  · rw [unit_erase t]; exact (f.tempered t (x 0 h.zero_le) (X.sites_eq _) univ 0).pos
  · simp only [pieces, Function.comp_def, corner_eq_corner_erase_mul (i _), corner_eq_corner_erase_mul (i₀ _), corner_eq_corner_erase_mul (i₁ _)] at l
    rw [unit_erase t]; exact l

end

include t r in
theorem follows (e : 𝓕.𝒰 = hyperfilter ℕ) (z : ∀ c, (B c).IsBlock) (x : X.Tempered 𝓕 κ) (u : Undoes 𝓕 φ L L') {T : ℕ → Setting v.variety}
    (w : ∀ m, Serves φ κ B X (T m)) (q : ∀ η > 0, ∃ m q, 𝓕.IsProductOfWidth η q ∧ 𝓕.Equivalent (T m).copy.sys (s.copy.sys * (L' * q))) :
    Follows f.ops (fun m => pieces φ B X (T m)) (fun m => (T m).unit (κ * ∏ j, ((B j).copy φ 0).rank)) (pieces φ B X s)
      (s.unit (κ * ∏ j, ((B j).copy φ 0).rank)) := by
  have o (c) := r.off.union (r.apart_partialTwigProduct (univ.erase c) 0)
  have d (c a) := ((B c).off a t (f.off_erase (φ := φ) univ 0 c)).union fun n => (r.apart n c).symm
  have p (c) := (f.tempered t (x 0 h.zero_le) (X.sites_eq _) (univ.erase c) 0).pos
  have k (c) := u.equivalent (fun n => ((B c).leaf n).mem 1) (z c).width
  refine ⟨.of_forall (r.suits univ (e := 0) h.zero_le).unit_pos, .of_forall (f.acts r · 1), ?_, ?_⟩ <;> simp only [Almost, ← e]
  · intro ι β α _ _ _ c e e₁ e₀ _ _ j i i₁ i₀ a b y
    have := s.kills (x := f.spot φ a b) (o c) (f.suits_spot a b i i₁ i₀ r) (p c) (d c 1) (f.suits_spot_mul a b t i i₁ i₀ r 1) u.left u.right (k c)
      (fun η l => let ⟨m, q, l, e⟩ := q η l; ⟨q, l, f.acyclic_spot a b t i i₁ i₀ (w m) (z c) x e (y m)⟩) (d c 0) (((z c).start ▸ (B c).width).null t)
      ((B c).rank_copy_eq t 1).symm (f.suits_spot_mul a b t i i₁ i₀ r 0) (t := fun n => ((B c).leaf n).op 0 j)
      fun n => have l := ((B c).leaf n).isLocal 0 j; ⟨l.const, Leaf.on_op .., l.space, l.K _⟩
    simp only [pieces, Function.comp_def, corner_up (i _), corner_up (i₀ _), corner_eq_corner_erase_mul (i _), corner_eq_corner_erase_mul (i₁ _)]
    rwa [unit_erase t] at this
  · intro α _ c e e₀ g i i₀ b y
    have a (n) (k : Empty) (_ : Unit) : (f.ops n).Word c e e 0 := k.elim
    replace b (n) (_ : Unit) := b n
    have := s.generates (x := f.spot φ a b) (o c) (f.suits_spot a b (fun _ => i) (fun _ => i) i₀ r) (p c) (d c 1)
      (f.suits_spot_mul a b t (fun _ => i) (fun _ => i) i₀ r 1) u.left u.right (k c) fun η l => let ⟨m, q, l, e⟩ := q η l
        ⟨q, l, f.acyclic_spot a b t (fun _ => i) (fun _ => i) i₀ (w m) (z c) x e (by simp only [kernelImageRank_empty]; exact y m)⟩
    simp only [unit_erase t, Family.Little, Setting.kernelImageRank, Pi.one_apply, kernelImageRank_empty] at this
    simp only [pieces, corner_up i, corner_up (i₀ _)]; exact this

end Fresh

end

end SteinbergRankThree.Picard.Modules
