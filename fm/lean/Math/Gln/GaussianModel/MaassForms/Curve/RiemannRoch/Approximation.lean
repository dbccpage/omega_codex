import Gln.GaussianModel.MaassForms.Curve.RiemannRoch.Multiplication
import Gln.GaussianModel.MaassForms.RichFields.ApproximateSequence

noncomputable section

namespace Maass.Roch

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Divisor

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} (v : C.Var) {T T' : Frame Ω G P} {E : Divisor G P} {A B S N N' : Ω.Sub ι} {ε : ℝ} {M : Marking Ω G P ι}

structure Approx (T : Frame Ω G P) (A N : Ω.Sub ι) : Prop where
  mem : T ∈ v.frames
  off : On T.sitesᶜ A
  const : v.const N
  le : N ≤ (T.K 0).pow ι
  near : ∀ ε > 0, ∃ S ≤ N, v.const S ∧ exc N S ≤ ε ∧ ∀ᶠ α in thin G, dev T v.pt S A α ≤ ε
  contains : ∀ ε > 0, ∃ δ > 0, ∀ S, v.const S → S ≤ (T.K 0).pow ι → (∀ᶠ α in thin G, dev T v.pt S A α ≤ δ) → exc S N ≤ ε

theorem exists_approx (m : T ∈ v.frames) (o : On T.sitesᶜ A) : ∃ N, Approx v T A N := by
  have lo (S) : IsBoundedUnder (· ≥ ·) (thin G) (dev T v.pt S A) := isBoundedUnder_of ⟨0, fun _ => deviation_nonneg₂⟩
  have hi {S} (l : S ≤ (T.K 0).pow ι) : IsBoundedUnder (· ≤ ·) (thin G) (dev T v.pt S A) := isBoundedUnder_of ⟨_, fun _ => valueExcess_le_card l⟩
  have co (S) := (lo S).isCoboundedUnder_le
  have h := isApproxLimit (P := fun S => v.const S ∧ S ≤ (T.K 0).pow ι) (e := fun S => limsup (dev T v.pt S A) (thin G)) ⟨Class.bot _, bot_le⟩
    (limsup_le_of_le (co _) (.of_forall fun _ => (valueExcess_eq_zero_of_le bot_le).le)) fun X Y x y => ⟨⟨Class.sup _ x.1 y.1, sup_le x.2 y.2⟩,
      (limsup_le_limsup (.of_forall fun _ => valueExcess_sup_le) (co _) (isBoundedUnder_le_add (hi x.2) (hi y.2))).trans
        (limsup_add_le (lo _) (hi x.2) (co _) (hi y.2))⟩
  have c := h.mem v.const.closed fun _ => And.left
  refine ⟨_, m, o, c, h.le fun _ => And.right, fun ε p => ?_, fun ε p => ?_⟩
  · obtain ⟨S, s, e, d⟩ := h.near ε p
    refine ⟨_ ⊓ S, inf_le_left, Class.inf _ c s.1, ?_, (eventually_lt_of_limsup_lt e (hi s.2)).mono fun _ l => (valueExcess_mono inf_le_right le_rfl).trans l.le⟩
    rw [excess_self_inf₂]; exact (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le d.le)
  · obtain ⟨δ, d, k⟩ := h.contains ε p
    exact ⟨_, half_pos d, fun S s l e => (k S ⟨s, l⟩ ((limsup_le_of_le (co _) e).trans_lt (half_lt_self d))).le⟩

theorem eq_bot_of_nonpos (l : S ≤ (T.K 0).pow ι) (h : T.width ≤ 0) : S = ⊥ := by simpa [T.K_eq_bot.2 (h.trans (mass_nonneg 0))] using l

theorem exists_other (k : v.IsMarking M) (A : Ω.Sub κ) {R : Set Site} (c : R.Countable) (w : ℝ) :
    ∃ T ∈ v.frames, T.width = w ∧ Disjoint R T.sites ∧ On T.sitesᶜ A ∧ ∀ m ∈ M, On T.sitesᶜ m.2 := by
  obtain ⟨L, l, a, o⟩ := exists_sites k.finite A
  obtain ⟨T, m, e, d⟩ := v.exists_frame w (c.union l)
  rw [Set.disjoint_union_right] at d
  exact ⟨T, m, e, d.1.symm, On.compl a d.2, fun m i => On.compl (o m i) d.2⟩

namespace Approx

variable {v} (h : Approx v T A N)
include h

theorem sub (d : v.Div E) : Approx v (T.sub E) A (N ⊓ (T.K E).pow ι) := by
  have c := v.const.pow (κ := ι) (v.const_K h.mem d)
  have e {S} (l : S ≤ (T.K E).pow ι) (α) := valueExcess_subframe l h.off (v.disjoint_about d α)
  refine ⟨v.sub_mem h.mem d, h.off, Class.inf _ h.const c, by simp, fun ε p => ?_, fun ε p => ?_⟩
  · obtain ⟨S, l, s, a, b⟩ := h.near ε p
    exact ⟨_, inf_le_inf_right _ l, Class.inf _ s c, (excess_inf_right_le ..).trans a,
      b.mono fun α i => (e inf_le_right α).trans_le ((valueExcess_mono inf_le_left le_rfl).trans i)⟩
  · obtain ⟨δ, q, k⟩ := h.contains ε p
    refine ⟨δ, q, fun S s l i => ?_⟩
    rw [Frame.sub_K, add_zero] at l
    rw [excess_inf_of_le₂ l]; exact k S s (l.trans (pow_mono (T.K_le E))) (by simpa only [e l] using i)

theorem excess_le_of_section (p : 0 < ε) : ∃ δ > 0, ∀ S B, v.const S → S ≤ (T.K 0).pow ι → Sec T v.pt S B → On T.sitesᶜ B → exc B A ≤ δ → exc S N ≤ ε := by
  obtain ⟨δ, q, k⟩ := h.contains ε p
  exact ⟨_, half_pos q, fun S B c l s o e => k S c l ((s.small (half_pos q)).mono fun α i => (deviation_le_add l o h.off).trans (by linarith))⟩

variable (h' : Approx v T' A N') (w : T.width = T'.width) (k : v.IsMarking M) (o : ∀ m ∈ M, On T.sitesᶜ m.2) (o' : ∀ m ∈ M, On T'.sitesᶜ m.2)

include h' w k o o' in
theorem rk_le_of_disjoint (d : Disjoint T.sites T'.sites) : rk (N ⊓ T.marks M) / T.unit ≤ rk (N' ⊓ T'.marks M) / T'.unit := by
  have u := T.unit_pos; have u' := T'.unit_pos
  obtain p | p := le_or_gt T.width 0
  · simp [eq_bot_of_nonpos h.le p, eq_bot_of_nonpos h'.le (w ▸ p)]
  refine le_of_forall_pos_le_add fun ε q => ?_
  obtain ⟨δ, z, c⟩ := h'.excess_le_of_section (ε := ε / 3 * T'.unit) (by positivity)
  obtain ⟨S, -, s, a, b⟩ := h.near (min δ (ε / 3 * T.unit)) (by positivity)
  obtain ⟨α, b, e⟩ := (b.and (exists_value v h.mem h'.mem d p w k (fun m i => ⟨o m i, o' m i⟩) h.off h'.off (div_pos q three_pos))).exists
  obtain ⟨V, Z, f, z, l, sec, r, e, -⟩ := e (S ⊓ T.marks M) (Class.inf _ s (const_marks h.mem k)) inf_le_right
  have c := c Z V z (l.trans marks_le) sec f.2 (e.trans_le ((valueExcess_mono inf_le_left le_rfl).trans (b.trans (min_le_left ..))))
  rw [← excess_inf_of_le₂ l] at c
  have key {X Y : Ω.Sub ι} {t : ℝ} (p : 0 < t) (h : exc X Y ≤ ε / 3 * t) : rk X / t ≤ rk Y / t + ε / 3 := by
    rw [div_add' _ _ _ p.ne']; gcongr; linarith [rk_le_rk_add_excess X Y]
  linarith [key u' c, key u ((excess_inf_right_le N S (T.marks M)).trans (a.trans (min_le_right ..)))]

include h' w k o o' in
theorem rk_le : rk (N ⊓ T.marks M) / T.unit ≤ rk (N' ⊓ T'.marks M) / T'.unit := by
  obtain ⟨U, m, e, d, a, f⟩ := exists_other v k A (T.countable.union T'.countable) T.width
  obtain ⟨Z, z⟩ := exists_approx v m a
  rw [Set.disjoint_union_left] at d
  exact (h.rk_le_of_disjoint z e.symm k o f d.1).trans (z.rk_le_of_disjoint h' (e.trans w) k f o' d.2.symm)

theorem exists_level : ∃ g, Level v T N g := by
  choose! B b e _ using fun r (p : 0 ≤ r) => v.exists_div 0 p
  have k {E B} (a : v.Div E) (b : v.Div B) (e : E.mass = B.mass) : rk (N ⊓ (T.K E).pow ι) ≤ rk (N ⊓ (T.K B).pow ι) := by
    simpa [div_le_div_iff_of_pos_right T.unit_pos] using (h.sub a).rk_le (h.sub b) (by simp [e]) marking_empty (by simp) (by simp)
  refine ⟨fun r => exc N ((T.K (B r)).pow ι) / T.unit, h.mem, h.const, h.le, 0, fun E a _ => ?_⟩
  have n := E.mass_nonneg
  rw [mul_div_cancel₀ _ T.unit_pos.ne', excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, (k a (b _ n) (e _ n).symm).antisymm (k (b _ n) a (e _ n))]

theorem sec : Sec T v.pt N A := .of_small fun ε p => by
  obtain ⟨g, l⟩ := h.exists_level
  have u := T.unit_pos
  have b : BddAbove (.range fun r : Set.Ioi (0 : ℝ) => g r / r) :=
    ⟨_, Set.forall_mem_range.2 fun r => (div_le_iff₀' r.2).2 (l.le_rk (.of_le le_top) (by simp) r.2)⟩
  obtain ⟨⟨r, (q : 0 < r)⟩, big⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ r : Set.Ioi (0 : ℝ), g r / r) (div_pos p four_pos))
  obtain ⟨S, le, s, e, t⟩ := h.near (min (ε / 4) (ε / 4 * r * T.unit)) (by positivity)
  filter_upwards [t, thin_mass_pos, (tendsto_mass_thin.mul_const (Nat.card ι : ℝ)).eventually_le_const (u := ε / 4 * r)
    (by rw [zero_mul]; positivity)] with α a z c
  have : (α.mass * Nat.card ι + exc N S / T.unit) / r ≤ ε / 2 := by
    rw [div_le_iff₀ q]; linarith [(div_le_iff₀ u).2 (e.trans (min_le_right ..))]
  refine (valueExcess_triangle S).trans ?_
  linarith [l.deviation_le s le q z, le_ciSup b ⟨_, z⟩, a.trans (min_le_left ..)]

end Approx

theorem Γ_eq (T : Frame Ω G P) (A : Ω.Sub ι) : v.Γ T A = ⨆ (S) (_ : v.const S ∧ S ≤ (T.K 0).pow ι ∧ Sec T v.pt S A), S := by
  rw [Curve.Var.Γ, sSup_eq_iSup]
  exact iSup_congr fun S => iSup_congr_Prop (and_congr_right' (and_congr_right fun l => tendsto_congr fun _ => jets_eq l)) fun _ => rfl

theorem Sec.le_Γ {v : C.Var} (s : Sec T v.pt S A) (c : v.const S) (l : S ≤ (T.K 0).pow ι) : S ≤ v.Γ T A := by
  rw [Γ_eq]; exact le_iSup₂_of_le S ⟨c, l, s⟩ le_rfl

theorem Γ_le_iff : v.Γ T A ≤ B ↔ ∀ S, v.const S → S ≤ (T.K 0).pow ι → Sec T v.pt S A → S ≤ B := by simp [Γ_eq]

theorem const_Γ (T) (A : Ω.Sub ι) : v.const (v.Γ T A) := by rw [Γ_eq]; exact v.const.iSup_mem fun _ => v.const.iSup_mem And.left

theorem Γ_le (T) (A : Ω.Sub ι) : v.Γ T A ≤ (T.K 0).pow ι := (Γ_le_iff v).2 fun _ _ l _ => l

theorem Γ_mono (T) (h : A ≤ B) : v.Γ T A ≤ v.Γ T B := (Γ_le_iff v).2 fun _ c l s => (s.mono le_rfl h).le_Γ c l

theorem Γ_move (g) (T : Frame Ω G P) (A : Ω.Sub ι) : v.Γ (T.move g) (perm g A) = perm g (v.Γ T A) := by
  have : Surjective fun X : Ω.Sub ι => perm g X := fun X => ⟨_, perm_perm_inv g X⟩
  rw [Γ_eq, Γ_eq, ← this.iSup_comp]
  simp only [Sec, valueExcess_move_perm, Frame.move_K, ← Lax.map_pow, Emb.le_iff, SubField.perm_iff, Emb.map_iSup]

theorem on_Γ {R : Set Site} (T : Frame Ω G P) (o : On R A) : On (T.sites ∪ R) (v.Γ T A) := by
  obtain ⟨L, s, c, o⟩ := On.exists_countable o
  refine On.mono ((on_iff (T.countable.union c)).2 fun g h => ?_) (by gcongr)
  rw [← Γ_move, On.fixed (On.inr o) h, move_eq fun s i => h s (.inl i)]

variable (m : T ∈ v.frames) (a : On T.sitesᶜ A)
include m a

theorem approx_Γ : Approx v T A (v.Γ T A) := by
  obtain ⟨N, h⟩ := exists_approx v m a
  rwa [le_antisymm ((Γ_le_iff v).2 fun S c l s => excess_eq_zero₂.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε p =>
    (h.contains ε p).elim fun _ k => k.2 S c l (s.small k.1)) (exc_nonneg ..))) (h.sec.le_Γ h.const h.le)]

theorem sec_Γ : Sec T v.pt (v.Γ T A) A := (approx_Γ v m a).sec

theorem Γ_sub (d : v.Div E) : v.Γ (T.sub E) A = v.Γ T A ⊓ (T.K E).pow ι := by
  have h := (approx_Γ v m a).sub d
  refine le_antisymm ((Γ_le_iff v).2 fun S c l s => ?_) (h.sec.le_Γ h.const h.le)
  rw [Frame.sub_K, add_zero] at l
  exact le_inf (Sec.le_Γ (Tendsto.congr (fun α => valueExcess_subframe l a (v.disjoint_about d α)) s) c (l.trans (pow_mono (T.K_le E)))) l

theorem Γ_inf (b : On T.sitesᶜ B) : v.Γ T (A ⊓ B) = v.Γ T A ⊓ v.Γ T B :=
  le_antisymm (le_inf (Γ_mono v T inf_le_left) (Γ_mono v T inf_le_right))
    (((sec_Γ v m a).inf (sec_Γ v m b) a b).le_Γ (Class.inf _ (const_Γ ..) (const_Γ ..)) (inf_le_left.trans (Γ_le ..)))

theorem Γ_const (c : v.const A) : v.Γ T A = A ⊓ (T.K 0).pow ι :=
  le_antisymm (le_inf ((sec_Γ v m a).le v m (const_Γ ..) (Γ_le ..) c a) (Γ_le ..))
    ((Sec.of_le inf_le_left).le_Γ (Class.inf _ c (Class.pow _ (v.const_K_zero m))) inf_le_right)

theorem excess_sections_sections_le (p : 0 < ε) : ∃ δ > 0, ∀ B, On T.sitesᶜ B → exc B A ≤ δ → exc (v.Γ T B) (v.Γ T A) ≤ ε :=
  ((approx_Γ v m a).excess_le_of_section p).imp fun _ => .imp_right fun h B b => h _ B (const_Γ ..) (Γ_le ..) (sec_Γ v m b) b

variable (k : v.IsMarking M) (o : ∀ m ∈ M, On T.sitesᶜ m.2)
include o

theorem Γ_marks_sub (d : v.Div E) (f : ∀ m ∈ M, Disjoint m.1 E) : v.Γ (T.sub E) A ⊓ (T.sub E).marks M = v.Γ T A ⊓ T.marks M ⊓ (T.K E).pow ι := by
  rw [Γ_sub v m a d, marks_sub o f, ← inf_inf_distrib_right]

include k

theorem rk_Γ_marks : rk (v.Γ T A ⊓ T.marks M) = T.unit * v.h0m M A T.width := by
  rw [mul_comm, ← div_eq_iff T.unit_pos.ne', Curve.Var.h0m]
  refine (IsGreatest.csSup_eq ⟨by exact ⟨T, m, rfl, a, o, rfl⟩, ?_⟩).symm
  rintro _ ⟨T', m', w, a', o', rfl⟩
  exact (approx_Γ v m' a').rk_le (approx_Γ v m a) w k o' o

theorem thin_value (p : 0 < T.width) (q : 0 < ε) : ∀ᶠ α in thin G, ∀ S, v.const S → S ≤ T.marks M →
    ∃ V, v.field V ∧ rk S / T.unit ≤ v.h0m M V T.width + ε ∧ exc V A = dev T v.pt S A α ∧ rk V = dev T v.pt S ⊥ α := by
  obtain ⟨T', m', w, d, a', o'⟩ := exists_other v k A T.countable T.width
  filter_upwards [exists_value v m m' d p w.symm k (fun n i => ⟨o n i, o' n i⟩) a a' q] with α e S s l
  obtain ⟨V, Z, x, c, le, sec, big, e⟩ := e S s l
  have i := rk_mono (le_inf (sec.le_Γ c (le.trans marks_le)) le)
  rw [rk_Γ_marks v m' x.2 k o', w, ← div_le_iff₀' T'.unit_pos] at i
  exact ⟨V, x.1, by linarith, e⟩

theorem rk_Γ_marks_inf (d : v.Div E) (f : ∀ m ∈ M, Disjoint m.1 E) :
    rk (v.Γ T A ⊓ T.marks M ⊓ (T.K E).pow ι) = T.unit * v.h0m M A (T.width - E.mass) := by
  rw [← Γ_marks_sub v m a o d f]; exact rk_Γ_marks v (v.sub_mem m d) a k o

theorem level_Γ : Level v T (v.Γ T A ⊓ T.marks M) fun r => v.h0m M A T.width - v.h0m M A (T.width - r) :=
  ⟨m, Class.inf _ (const_Γ ..) (const_marks m k), inf_le_right.trans marks_le, (exists_above k).imp fun B h E d f => by
    rw [excess_eq_rank_sub_rank_inf₂, rk_Γ_marks v m a k o, rk_Γ_marks_inf v m a k o d fun n i => f.symm.mono_left (h.2 n i), mul_sub]⟩

end Maass.Roch
