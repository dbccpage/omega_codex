import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FittingLemma

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal NNReal
variable {𝔻 𝔼 R R' Λ ι : Type} [AddCommGroup 𝔻] [AddCommGroup 𝔼] [Ring R] [Ring R'] [Ring Λ] {𝓡 : Graded 𝔻 R} {𝓢 : Graded 𝔼 R'} {ρ : SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞}
  {N N' : SubquotientModule₂ 𝔻 R Λ} {G : Gauge Λ} {θ : 𝔻 → R} {a b c t : 𝔻}

def SubquotientModule₂.Covers (N N' : SubquotientModule₂ 𝔻 R Λ) (𝓡 : Graded 𝔻 R) (G : Gauge Λ) : Prop := ∃ f, N.IsHom N' 𝓡 f ∧ ∀ t, G (N'.top t) (N.range N' f t) = 0

theorem SubquotientModule₂.Covers.pull {p Φ} (m : 𝓢.Maps 𝓡 p Φ) : N.Covers N' 𝓡 G → (N.pull p Φ).Covers (N'.pull p Φ) 𝓢 G | ⟨_, h, z⟩ => ⟨_, h.pull m, fun _ => z _⟩

set_option maxHeartbeats 800000 in
theorem SubquotientModule₂.Covers.thick {R : Type} [Sections R] {𝓡 : Graded ℚ R} {N N' : SubquotientModule₂ ℚ R Λ} {Y 𝒢 m} (k : N.Thick 𝓡 G Y 𝒢 m) : N.Covers N' 𝓡 G → N'.Thick 𝓡 G Y 𝒢 m := by
  refine fun ⟨f, h, z⟩ => ⟨h.tgt, fun Ω _ Gen Rel t mem => le_trans ?_ (k.le t mem)⟩
  have sec {p} (i : p ∈ Gen ∪ Rel) (ω) := Graded.mem_sub (𝓡 := 𝓡) (p := (p.1, p.2 ω)) (mem p i ω) t
  let F := (f t).compLeft Ω
  let B : Submodule Λ (Ω → N'.V) := .pi .univ fun _ => N'.bot t
  have top {X} (l : X ⊆ Gen ∪ Rel) : N.span X t ≤ .pi .univ fun _ => N.top t := iSup₂_le fun p i => map_le_iff_le_comap.2 fun ξ x ω _ => k.top (sec (l i) ω) _ x
  have null : G (N'.span Gen t) ((N.span Gen t).map F ⊔ B) = 0 := G.iSup_eq_zero.2 fun p => G.iSup_eq_zero.2 fun i => by
    refine bot_unique ((G.anti_right ?_).trans ((G.map_le _ _ (N.range N' f _)).trans (z _).le))
    rw [SubquotientModule₂.range, Submodule.map_sup]
    refine sup_le ?_ (le_sup_of_le_right ?_)
    · rintro _ ⟨_, ⟨ξ, x, rfl⟩, rfl⟩
      refine mem_sup.2 ⟨F _, mem_map_of_mem (mem_iSup_of_mem p (mem_iSup_of_mem i (mem_map_of_mem x))), _, ?_, add_sub_cancel ..⟩
      exact fun ω _ => sub_mem_comm_iff.1 (h.comm (sec (.inl i) ω) x)
    rintro _ ⟨ξ, x, rfl⟩ ω _; exact h.tgt.bot (sec (.inl i) ω) _ x
  have rel : N.span Rel t ≤ (N'.span Rel t ⊔ B).comap F := iSup₂_le fun p i => by
    rintro _ ⟨ξ, x, rfl⟩
    obtain ⟨η, w, β, y, e⟩ := mem_sup.1 (h.top x)
    refine mem_comap.2 (mem_sup.2 ⟨_, mem_iSup_of_mem p (mem_iSup_of_mem i (mem_map_of_mem w)), _, ?_, add_sub_cancel ..⟩)
    intro ω _
    have := add_mem (h.comm (sec (.inr i) ω) x) (h.tgt.bot (sec (.inr i) ω) _ y)
    rwa [sub_add, ← map_sub, ← eq_sub_of_add_eq e] at this
  refine (G.triangle _ ((N.span Gen t).map F ⊔ B) _).trans ?_
  rw [null, zero_add, ← G.self_inf (N.span Gen t)]
  refine (G.sup_le_add ..).trans ?_
  rw [G.eq_zero (X := B) le_sup_right, add_zero, G.map_left]
  refine G.anti_right fun ξ ⟨x, w⟩ => ?_
  obtain ⟨u, i, v, j, rfl⟩ := mem_sup.1 w
  exact add_mem (rel i) (mem_sup_right fun ω o => h.bot (((N.top t).add_mem_iff_right (top Set.subset_union_right i ω o)).1 (top Set.subset_union_left x ω o)) (j ω o))

abbrev SubquotientModule₂.shift (N : SubquotientModule₂ 𝔻 R Λ) (a : 𝔻) : SubquotientModule₂ 𝔻 R Λ := N.along (· - a) id

theorem Graded.maps_shift (𝓡 : Graded 𝔻 R) (a : 𝔻) : 𝓡.Maps 𝓡 (· - a) fun _ _ => id := Graded.maps_hom (RingHom.id R) (by simp)

structure IsPowers (θ : 𝔻 → R) : Prop where
  add (a b : 𝔻) : θ (a + b) = θ a * θ b
  comm (a : 𝔻) (s : R) : Commute (θ a) s

abbrev SubquotientModule₂.times (N : SubquotientModule₂ 𝔻 R Λ) (θ : 𝔻 → R) (a : 𝔻) : 𝔻 → Submodule Λ N.V := N.ideal {(a, θ a)} N.top

namespace IsPowers
variable (p : IsPowers θ) (h : N.Over 𝓡) (x : θ a ∈ 𝓡.sec a)
include p h x

theorem stable : N.Stable 𝓡 (N.times θ a) := h.ideal (Graded.isIdeal_scalar x (p.comm a)) h.top

theorem map_times (y : θ b ∈ 𝓡.sec b) (t) : (N.times θ b (t - a)).map (N.act (t - a) t (θ a)) = N.times θ (a + b) t := by
  simp only [SubquotientModule₂.times, SubquotientModule₂.ideal_singleton]
  rw [← map_comp, ← sub_sub, p.add, h.mul (b := t - a) (by simpa) (by simpa)]; rfl

theorem times_le (y : θ b ∈ 𝓡.sec b) : N.times θ (a + b) ≤ N.times θ a := fun t =>
  (p.map_times h x y t).ge.trans ((map_mono ((h.ideal_le (Set.singleton_subset_iff.2 y)).trans h.part_le)).trans SubquotientModule₂.ideal_singleton.ge)

theorem isHom {A} (st : N.Stable 𝓡 A) (le : N.times θ a ≤ A) : (N.shift a).IsHom (N.sub A) 𝓡 fun t => N.act (t - a) t (θ a) :=
  have x' (t) : θ a ∈ 𝓡.sec (t - (t - a)) := by simpa
  ⟨h.pull (𝓡.maps_shift a), h.sub st, fun m => mem_sup_left (le _ (SubquotientModule₂.mem_ideal (N := N) (p := (a, θ a)) rfl rfl m)), fun _ => h.bot (x' _) _,
    fun {u v s ξ} m _ => Set.mem_of_eq_of_mem (sub_eq_zero.2 ((h.act_act (x' v) (by simpa) ξ).trans ((congrArg (N.act _ _ · ξ) (p.comm a s).eq).trans (h.act_act m (x' u) ξ).symm)))
      (zero_mem (N.bot v))⟩

theorem fitting (r : IsRank 𝓡 ρ) (y : θ b ∈ 𝓡.sec b) {A} (st : N.Stable 𝓡 A) (le : N.times θ a ≤ A) :
    ρ (N.sub A) + ρ ((N.quot (N.times θ b)).shift a) ≤ ρ (N.shift a) + ρ ((N.quot (N.times θ (a + b))).sub A) := by
  have hom := p.isHom h x st le
  refine (r.fitting (N := N.shift a) (N' := N.sub A) hom ((p.stable h y).pull (𝓡.maps_shift a)) fun _ => (h.ideal_le (Set.singleton_subset_iff.2 y)).trans h.part_le).trans
    (congrArg (fun B => _ + ρ (N.mod A B)) (funext fun t => ?_)).le
  change N.bot t ⊔ ((N.times θ b (t - a)).map _ ⊔ N.bot t) = N.bot t ⊔ _
  rw [p.map_times h x y, sup_comm _ (N.bot t), sup_left_idem]

end IsPowers

variable {k : ℕ} {J : Fin k → 𝔻 → Submodule Λ N.V}

theorem IsPowers.exists_split (p : IsPowers θ) (h : N.Over 𝓡) (z : k ≠ 0) (j : ∀ i, N.Stable 𝓡 (J i)) (x : θ a ∈ 𝓡.sec a) (y : θ b ∈ 𝓡.sec b) (w : θ c ∈ 𝓡.sec c)
    (glue : ∀ t, G (.pi .univ fun _ : Fin k => N.times θ c t) ((N.top t).map (.pi fun _ => .id) ⊔ (N.quots J).bot t) = 0) :
    let inner := N.mod (N.times θ (b + a)) fun t => ⨅ i, N.bot t ⊔ J i t; let Q e i := (N.quot (N.times θ e)).quot (J i)
    ∃ E, (N.shift (b + a)).Covers E 𝓡 G ∧ (∀ t, E.len G t + ∑ i, (Q b i).len G t ≤ ∑ i, (Q (b + a + c + b) i).len G t ∧
        ∑ i, (N.quot (J i)).len G t ≤ inner.len G t + ∑ i, (Q (b + a + c + b) i).len G t) ∧
      ∀ ρ, IsFirm 𝓡 G ρ → ρ inner + ∑ i, ρ ((Q b i).shift (b + a + c)) ≤ ∑ i, ρ ((N.quot (J i)).shift (b + a + c)) + ρ E := by
  intro inner Q
  let B := N.quots J
  let Δ : N.V →ₗ[Λ] B.V := .pi fun _ => .id
  have o : B.Over 𝓡 := h.quots j
  have u : θ (b + a) ∈ 𝓡.sec (b + a) := p.add .. ▸ 𝓡.mul_mem y x
  have v : θ (b + a + c) ∈ 𝓡.sec (b + a + c) := p.add _ c ▸ 𝓡.mul_mem u w
  have v' : θ (b + a + c + b) ∈ 𝓡.sec (b + a + c + b) := p.add _ b ▸ 𝓡.mul_mem v y
  let D t := (N.times θ (b + a) t).map Δ
  have stD : B.Stable 𝓡 D := by rintro _ _ _ m _ ⟨ξ, i, rfl⟩; exact ⟨_, p.stable h u m _ i, rfl⟩
  have st := stD.sup (p.stable o v)
  have null (t) : G ((D ⊔ B.times θ (b + a + c)) t) (D t ⊔ B.bot t) = 0 := by
    refine bot_unique ((G.sup_le_add ..).trans ?_)
    rw [G.eq_zero le_sup_left, zero_add, ← p.map_times o u w]
    refine (G.mono (map_mono ?_) ?_).trans ((G.map_le (B.act _ t (θ (b + a))) ..).trans (glue (t - (b + a))).le)
    · exact SubquotientModule₂.ideal_le_iff.2 fun q m ξ i l e => SubquotientModule₂.mem_ideal (N := N) m rfl (i l e)
    exact map_le_iff_le_comap.2 (sup_le (map_le_iff_le_comap.2 fun ξ i => mem_sup_left ⟨_, SubquotientModule₂.mem_ideal (N := N) (p := (b + a, θ _)) rfl rfl i, rfl⟩)
      fun _ i => mem_sup_right (o.bot (by simpa) _ i))
  have hom : inner.IsHom (B.sub D) 𝓡 fun _ => Δ := ⟨h.mod (p.stable h u) (.iInf fun i => h.bot.sup (j i)), o.sub stD, fun i => mem_sup_left ⟨_, i, rfl⟩,
    fun _ m i _ => (mem_iInf _).1 m i, fun _ _ => Set.mem_of_eq_of_mem (sub_self _) (Submodule.zero_mem _)⟩
  have first {ρ} (r : IsFirm 𝓡 G ρ) : ρ inner ≤ ρ (B.sub (D ⊔ B.times θ (b + a + c))) :=
    (r.iso hom (fun _ => hom.tgt.part_le.trans le_sup_left) fun _ _ _ m => (mem_iInf _).2 (m · trivial)).trans
      (r.null (N := B.sub (D ⊔ B.times θ (b + a + c))) (A := D) (B := B.bot) (o.sub st) (o.sub stD) le_sup_left le_rfl null fun _ => G.self _)
  have sum {ρ e} (r : IsRank 𝓡 ρ) (m : θ e ∈ 𝓡.sec e) : ρ (B.quot (B.times θ e)) = ∑ i, ρ (Q e i) :=
    (congrArg ρ (SubquotientModule₂.cut_quots _)).trans (r.quots (h.quot (p.stable h m)) z j)
  have le : D ⊔ B.times θ (b + a + c) ≤ B.times θ b := le_trans (b := B.times θ (b + a)) (sup_le (fun t => map_le_iff_le_comap.2 (SubquotientModule₂.ideal_le_iff.2 fun q m ξ i =>
    SubquotientModule₂.mem_ideal (N := B) (A := B.top) (t := t) (ξ := Δ ξ) m rfl fun _ _ => i)) (p.times_le o u w)) (p.times_le o y x)
  have top {e} (m : θ e ∈ 𝓡.sec e) : B.times θ e ≤ B.top := fun _ => (o.ideal_le (Set.singleton_subset_iff.2 m)).trans o.part_le
  have o' := o.quot (p.stable o v')
  refine ⟨(B.quot (B.times θ (b + a + c + b))).sub (D ⊔ B.times θ (b + a + c)), ?_, fun t => ⟨?_, ?_⟩, fun ρ r => ?_⟩
  · have k := p.isHom h u (p.stable h u) le_rfl
    refine ⟨fun t => Δ ∘ₗ N.act (t - (b + a)) t (θ (b + a)), ⟨k.src, o'.sub st, fun i => mem_sup_left (mem_sup_left ⟨_, SubquotientModule₂.mem_ideal (N := N) (p := (b + a, θ _)) rfl rfl i, rfl⟩),
      fun i m => mem_sup_left fun _ _ => mem_sup_left (k.bot i m), fun m i => mem_sup_left fun _ _ => mem_sup_left (k.comm m i)⟩, fun t => ?_⟩
    exact bot_unique ((G.anti_right (sup_le_sup ((map_mono SubquotientModule₂.ideal_singleton.le).trans (map_comp ..).ge) le_sup_left)).trans (null t).le)
  · rw [← sum (isRank_len t) y, ← sum (isRank_len t) v', ← SubquotientModule₂.Over.len_add (N := B.quot (B.times θ (b + a + c + b))) (A := D ⊔ B.times θ (b + a + c)) o' st (le.trans (top y))]
    exact add_le_add le_rfl (G.anti_right (sup_le (sup_le_sup_left ((p.times_le o v y t).trans (le_sup_right.trans (le t))) _) (le_sup_of_le_right (le t))))
  · rw [← sum (isRank_len t) v', ← (isRank_len t).quots h z j, ← o.len_add st (le.trans (top y))]
    refine add_le_add (((isRank_len t).le_hom (N := inner) (N' := B.sub (D ⊔ B.times θ (b + a + c))) (f := fun _ => Δ)
      ⟨hom.src, o.sub st, fun i => mem_sup_left (mem_sup_left ⟨_, i, rfl⟩), hom.bot, hom.comm⟩).trans (add_le_of_nonpos_right ?_))
        (G.anti_right (sup_le_sup_left (le_sup_of_le_right (p.times_le o v y t)) _))
    exact (G.mono (o.sub st).part_le le_sup_right).trans (null t).le
  have r' := r.1.pull (𝓡.maps_shift (b + a + c))
  grw [first r, ← sum r' y, ← r'.quots h z j]
  exact p.fitting o v r.1 y st le_sup_right

end FormsAsCovers.Blur.ModuleRanks
