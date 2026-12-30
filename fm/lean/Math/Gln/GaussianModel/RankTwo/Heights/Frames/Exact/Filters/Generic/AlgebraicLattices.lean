import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Pieces
import Gln.GaussianModel.RankTwo.Points.Skew.Irreducible

namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Points Component ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {X Y : Samp K Q.P} {Z : Sys (Fun K)} {N J : K.Sub Unit} {A : (Fun K).Sub Unit} {B : Q.P → K.Sub Unit} {v : Weight Q.P} {r Λ : ℝ}

section
variable {l l' : Filter Q.P} {a : Q.P → Member → K.Sub Unit} {x : Member → (Fun K).Sub Unit}

theorem mem_adjoin (t : Tracks l (fun _ => (Fun.const K).invOn) a x B A) : (Fun.const K).range.adjoin x A :=
  SubField.adjoin_iff_span.2 <| Metric.mem_closure_iff.2 fun ε p => let ⟨e, d, _⟩ := t ε p; ⟨_, Class.adjoin_iff_expr.2 ⟨e, rfl⟩, d⟩

theorem tracks_sup (h : TendsToType (l ⊔ l') (fun _ => (Fun.const K).invOn) a x) (w : Tracks l (fun _ => (Fun.const K).invOn) a x B A)
    (g : Tracks l' (fun _ => (Fun.const K).invOn) a x B A) : Tracks (l ⊔ l') (fun _ => (Fun.const K).invOn) a x B A := by
  obtain ⟨C, t⟩ := h.exists_values (mem_adjoin w)
  have k {m} (i : m ≤ l ⊔ l') : TendsToType m (fun _ => (Fun.const K).invOn) a x := fun _ _ p u C k => (h p u C k).mono_left i
  refine t.of_dist ?_
  simpa only [dist_self] using ((k le_sup_left).tendsto_dist w (t.of_le le_sup_left)).sup ((k le_sup_right).tendsto_dist g (t.of_le le_sup_right))

theorem exists_tracks [l.NeBot] {y} (π : Member → Member) (h : TendsToType l (fun _ => (Fun.const K).invOn) a x)
    (t : Tracks l (fun _ => (Fun.const K).invOn) (fun z m => a z (π m)) y B A) : ∃ A, Tracks l (fun _ => (Fun.const K).invOn) a x B A := by
  have (n : ℕ) : ∃ A C, Tracks l (fun _ => (Fun.const K).invOn) a x C A ∧ ∀ᶠ z in l, dist (B z) (C z) < 1 / (n + 1) := by
    obtain ⟨r, -, d⟩ := t (1 / (n + 1)) (by positivity)
    exact ⟨_, _, (Tracks.sigma fun i => (Tracks.gen (π (r.g i).2)).copy (r.g i).1).image (.const r.const), d⟩
  choose A C t d using this
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨X, -, k⟩ := exists_tendsto_of_dist_le_add (X := A) z fun n m => le_of_tendsto (h.tendsto_dist (t n) (t m)) <| by
    filter_upwards [d n, d m] with z p q using (dist_triangle_left ..).trans (add_le_add p.le q.le)
  refine ⟨X, .of_near fun ε p => ?_⟩
  obtain ⟨n, e⟩ := (z.eventually_lt_const p).exists
  exact ⟨_, _, t n, dist_comm (A n) X ▸ (k n).trans_lt e, (d n).mono fun _ h => h.trans e⟩

end

theorem field_eq : (S.surf.map f).V.field = fnField S f := (S.surf.isChange f).field_eq_fnField

theorem ae_left : 𝓢.w.ae ≤ (𝓢.w + 𝓢.g).ae := le_sup_left.trans 𝓢.ae_eq.le
theorem ae_right : 𝓢.g.ae ≤ (𝓢.w + 𝓢.g).ae := le_sup_right.trans 𝓢.ae_eq.le

theorem samp_mem_lattices [HasLim B] (b : ∀ v ∈ ({𝓢.w, 𝓢.g} : Set _), Q.Values v A B) (N) : sampledSystem₂ N B ∈ lattices 𝓢 :=
  Submonoid.subset_closure ⟨N, A, B, ‹_›, by rw [field_eq]; exact mem_adjoin (b _ (.inl rfl)), b _ (.inl rfl), b _ (.inr rfl), rfl⟩

theorem samp_mem_lattices_of_add [HasLim B] (b : Q.Values (𝓢.w + 𝓢.g) A B) (N) : sampledSystem₂ N B ∈ lattices 𝓢 :=
  samp_mem_lattices (by rintro _ (rfl | rfl); exacts [b.of_le ae_left, b.of_le ae_right]) N

theorem mem_lattices [HasLim B] : sampledSystem₂ N B ∈ lattices 𝓢 ↔ ∃ A, ∀ v ∈ ({𝓢.w, 𝓢.g} : Set _), Q.Values v A fun z => N ⊓ B z := by
  refine ⟨fun h => ?_, fun ⟨A, v⟩ => sampled_inf_kernel N B ▸ samp_mem_lattices v N⟩
  let p (N) (B : Q.P → K.Sub Unit) := ∃ A, ∀ v ∈ ({𝓢.w, 𝓢.g} : Set _), Q.Values v A fun z => N ⊓ B z
  have copy {N B} [HasLim B] (h : p N B) (N' B') [HasLim B'] (e : sampledSystem₂ N B = sampledSystem₂ N' B') : p N' B' := by
    obtain ⟨⟨g, -, k⟩, A, v⟩ := And.intro (sample_eq_iff.1 e) h
    exact ⟨perm g A, fun w m => by simpa only [k] using Tracks.copy (v w m) g⟩
  refine Submonoid.closure_induction (motive := fun X _ => ∀ N B [HasLim B], X = sampledSystem₂ N B → p N B) ?_ ?_ ?_ h N B rfl
  · rintro _ ⟨N, A, B, _, -, w, g, rfl⟩
    refine copy ⟨Fun.const K N ⊓ A, ?_⟩
    rintro _ (rfl | rfl) <;> exact Tracks.inf (Q.values_const _ N) ‹_›
  · exact copy (N := ⊤) (B := fun _ => ⊥) ⟨⊥, fun v _ => by simpa using Q.values_bot v⟩
  · intro X Y _ _ x y
    obtain ⟨N, B, N', B', _, _, T, -, n, b, n', b', rfl, rfl⟩ := X.exists_pair Y
    obtain ⟨⟨A, v⟩, A', v'⟩ := And.intro (x _ _ rfl) (y _ _ rfl)
    rw [sampledSystem_mul n b n' b']
    refine copy ⟨Fun.const K (N ⊓ N') ⊓ (A ⊔ A'), fun w m => ?_⟩
    simpa only [RankTwoForms.inf_inf_sup n (b _) n' (b' _)] using Tracks.inf (Q.values_const w (N ⊓ N')) (Tracks.sup (v w m) (v' w m))

theorem mem_of_iso (h : X ∈ lattices 𝓢) (i : X.Iso Y) : Y ∈ lattices 𝓢 := by
  obtain ⟨N, N', B, R, _, g, rfl, rfl⟩ := i
  obtain ⟨A, v⟩ := mem_lattices.1 h
  simp only [← relImage_source_inf g (B _)]
  exact samp_mem_lattices (fun w m => Tracks.image (v w m) (Q.values_const _ R)) _

theorem IsAlg.of_rank (h : X ∈ lattices 𝓢) (e : ∀ z, X.rank z = r) (p : 0 < r) : IsAlg 𝓢 X := by
  have : 𝓢.w X.rank = r := by simp [funext e]
  exact ⟨h, this ▸ e, this ▸ p⟩

theorem IsAlg.of_isLattice (l : Q.IsLattice (𝓢.w + 𝓢.g) Z X) (e : ∀ z, X.rank z = r) (p : 0 < r) : IsAlg 𝓢 X := by
  obtain ⟨_, ⟨N, A, B, _, v, rfl, rfl⟩, i⟩ := l
  exact .of_rank (mem_of_iso (samp_mem_lattices_of_add v N) i) e p

variable (𝓢) in
theorem isAlg_plain (s) : IsAlg 𝓢 (Q.plain s) := .of_isLattice (Q.isLattice_plain _ s) (fun _ => Q.rank_plain) (by positivity)

variable (𝓢) in
theorem isAlg_const (p : 0 < exc N J) : IsAlg 𝓢 (sampledSystem₂ N fun _ => J) :=
  .of_rank (samp_mem_lattices_of_add (Q.values_const _ J) N) (by simp) p

theorem _root_.RankTwoForms.Heights.Space.IsConst.isAlg {M : Space K Q.P} (h : M.IsConst) (𝓢 : Surface K Q.P) : IsAlg 𝓢 M.toSample₂ := by
  have p := h.1.rank_pos
  rw [h.2] at p ⊢
  exact isAlg_const 𝓢 (N := M.source) (J := ⊥) (by simpa using p)

theorem type_add (F : 𝓢.Fits Q) : TendsToType (𝓢.w + 𝓢.g).ae (fun _ => (Fun.const K).invOn) Q.value fun m => fnOver S f (S.member m) :=
  fun _ _ p u C k => 𝓢.ae_eq ▸ (F.generic.type p u C k).sup (F.gauss.type p u C k)

theorem irreducible (F : 𝓢.Fits Q) : Q.Irreducible 𝓢.g := F.gauss.irreducible fun s k p Y l _ => by
  have e : (Q.plain s).source = ⊤ := by
    obtain ⟨g, e, -⟩ := Samp.exists_perm ⊤ (Q.plain s).kernel
    simpa [Q.samp_top_kernel_plain_eq] using e
  simpa [e] using F.steady (.plain 𝓢 s) k p Y (by simpa [e])

theorem generic_values_condition (h : Q.IsGeneric v) [HasLim B] (b : Q.Values v A B) : v.IsMeanExchangeable B := .of_turn fun g ε e => by
  obtain ⟨_, k, -, -, d⟩ := (S.surf.map f).V.swaps g ∅ Set.countable_empty (by simp) (X := A) (by rw [field_eq]; exact mem_adjoin b) ε e
  rw [Surf.const_eq] at k
  obtain ⟨Θ, -, rfl⟩ := k
  refine ⟨Θ, (h.mean_dist ?_ (Tracks.copy b g)).trans_lt d⟩
  have k := Q.values_const v (packAlong Unit Θ)
  rw [Hom.map_packAlong] at k
  unfold turn pack left inter
  exact (Tracks.inf k ((Tracks.finsetInf (fun i : Unit => Tracks.comap b (.pull (·, i))) _).comap .fst)).map .snd

namespace IsAlg

theorem iso (h : IsAlg 𝓢 X) (i : X.Iso Y) : IsAlg 𝓢 Y := ⟨mem_of_iso h.mem i, i.rank_eq ▸ h.rank, i.rank_eq ▸ h.pos⟩

section
variable [HasLim B] (h : IsAlg 𝓢 (sampledSystem₂ N B)) (F : 𝓢.Fits Q)
include h F

theorem exists_values : ∃ A, Q.Values (𝓢.w + 𝓢.g) A fun z => N ⊓ B z := (mem_lattices.1 h.mem).imp fun _ v => by
  have t := type_add F
  rw [Sample.Values]; rw [← 𝓢.ae_eq] at t ⊢
  exact tracks_sup t (v _ (.inl rfl)) (v _ (.inr rfl))

theorem share_eq (l : J ≤ N) : 𝓢.g.share B J = 𝓢.w.share B J := by
  obtain ⟨A, v⟩ := h.exists_values F
  have e (z) : exc J (N ⊓ B z) = exc J (B z) := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_of_le_left l]
  simpa only [Weight.share, e] using (F.gauss.share_eq (v.of_le ae_right) J).trans (F.generic.share_eq (v.of_le ae_left) J).symm

theorem rigid (k : ℝ) {Y} (l : Y ≤ lat N) : ∃ c, Tendsto (fun z => len Y (vanish (lat N) B (fun _ => k) z)) 𝓢.g.ae (𝓝 c) := by
  obtain ⟨A, v⟩ := h.exists_values F
  simp only [← len_congr_right (inf_vanish (A := B) (l.trans (lat_le_sub N)) (lat_le_sub N))]
  exact irreducible F (v.of_le ae_right) (Y := Y) (Z := twist k (lat N)) (by within)

end

variable (h : IsAlg 𝓢 X)
include h

theorem steady (s : Q.Steady 𝓢.w) : X.Steady 𝓢.w := by
  induction X using Samp.ind with | _ N B
  obtain ⟨A, v⟩ := mem_lattices.1 h.mem
  exact sampled_inf_kernel N B ▸ Samp.steady_sampled_of_steadyUnderRelations (s.allSteady (v _ (by simp)))

variable (F : 𝓢.Fits Q)
include F

theorem exists_evaluates : ∃ Z : Sys _, Z.Over (Fun.const K).range (fnField S f) ∧ 𝓢.w X.rank = Z.rank ∧ Q.Evaluates (𝓢.w + 𝓢.g) Z X := by
  induction X using Samp.ind with | _ N B
  obtain ⟨A, v⟩ := h.exists_values F
  have e := sampled_inf_kernel N B ▸ Sample.evaluates_sys v N
  have r := (e.of_le ae_left).isLattice.mean_rank F.generic
  exact ⟨_, Sys.over_sys.2 ⟨⟨N, trivial, rfl⟩, mem_adjoin v, by simpa [r] using h.pos⟩, r, e⟩

theorem hull_gauss (l : 0 ≤ Λ := by positivity) : X.hull 𝓢.g Λ = X.hull 𝓢.w Λ := by
  have e (J) := share_eq (J := J) (X.sampled_source_kernel.symm ▸ h) F
  exact le_antisymm (Weight.hull_le_hull _ fun J i => by rw [e J i]) (Weight.hull_le_hull _ fun J i => by rw [e J i])

theorem hull_add (l : 0 ≤ Λ := by positivity) : X.hull (𝓢.w + 𝓢.g) Λ = X.hull 𝓢.w (2 * Λ) := by
  have e (J) (i : J ≤ X.source) : Λ * (𝓢.w + 𝓢.g).share X.kernel J = 2 * Λ * 𝓢.w.share X.kernel J := by
    have := share_eq (X.sampled_source_kernel.symm ▸ h) F i
    simp only [Weight.share, Weight.add_apply] at this ⊢
    rw [this]; ring
  exact le_antisymm (Weight.hull_le_hull _ fun J i => (e J i).le) (Weight.hull_le_hull _ fun J i => (e J i).ge)

theorem old (m : v ∈ ({𝓢.w, 𝓢.g, 𝓢.w + 𝓢.g} : Set _) := by simp) : X.HasMeanExchangeableKernel v := by
  induction X using Samp.ind with | _ N B
  obtain ⟨A, b⟩ := h.exists_values F
  have w := generic_values_condition F.generic (b.of_le ae_left); have g := generic_values_condition F.gauss (b.of_le ae_right)
  rw [Samp.sampled_old_iff_old_inf]
  obtain rfl | rfl | rfl := m
  exacts [w, g, ⟨fun l => by simpa using (w.out l).add (g.out l)⟩]

end IsAlg

theorem _root_.RankTwoForms.Heights.Huge.IsLattice.mem_lattices {E : Lin} [Tensor E] {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {𝓢 : Surface ℋ.K ℋ.Q.toSample.P} {u Z X}
    (h : ℋ.IsLattice u Z X) (F : ℋ.Fits 𝓢) : X ∈ lattices 𝓢 := by
  obtain ⟨_, ⟨N, A, B, b, -, rfl⟩, i⟩ := h
  have := b.hasLim
  have e : ℋ.Q.w.ae ⊔ ℋ.γ.ae = (𝓢.w + 𝓢.g).ae := by rw [← 𝓢.ae_eq, ← F.w_eq, ← F.g_eq]
  obtain ⟨_, t⟩ := exists_tracks (Q := ℋ.Q.toSample) (l := ℋ.Q.w.ae ⊔ ℋ.γ.ae) (· * ratio u) (e ▸ type_add F.fits)
    (tracks_sup (Q := ℋ.Q.toSample) (ℋ.tendsToType u) b.points b.gauss)
  rw [e] at t
  exact mem_of_iso (samp_mem_lattices_of_add t _) i

theorem _root_.RankTwoForms.Heights.Huge.Holds.isAlg {E : Lin} [Tensor E] {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {𝓢 : Surface ℋ.K ℋ.Q.toSample.P} {u Z N}
    (h : ℋ.Holds u Z N) (F : ℋ.Fits 𝓢) : IsAlg 𝓢 N.toSample₂ := .of_rank (h.lattice.mem_lattices F) (congrFun h.valid.rank_toSample) h.valid.rank_pos

end RankTwoForms.Heights.ExactFrameFilter
