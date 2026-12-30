import Gln.GaussianModel.Foundations.Motives.Crossings.Translation

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
open scoped Pointwise
variable {Z : Flow} {A B B' C C' P P' : Z → ℝ} {a b : ℝ} {K K' U V : Set Z} {κ : Measure Z}

theorem _root_.GaussianFoundations.Zeros.Within.profile (w : Zeros.Within U B) : IsProfile B := .of_continuous w.1 w.2 w.3
theorem _root_.GaussianFoundations.Zeros.Within.isOpen (w : Zeros.Within U B) : IsOpenProfile B := .of_continuous w.profile w.1

theorem _root_.GaussianFoundations.Zeros.RadonOn.integrable_open (r : Zeros.RadonOn {1}ᶜ κ) (o : IsOpenProfile P) (s : 1 ∉ tsupport P) : Integrable P κ :=
  let ⟨_, h⟩ := o.3
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport P)).1 (Measure.integrableOn_of_bounded (r.finite o.4 (by simpa)).ne
    o.2.measurable.aestronglyMeasurable (.of_forall fun z => (Real.norm_of_nonneg (o.1 z)).trans_le (h ⟨z, rfl⟩)))

variable (Z) in
theorem exists_rings : ∃ R : ℕ → Set Z, Monotone R ∧ (∀ n, IsCompact (R n) ∧ R n ⊆ {1}ᶜ) ∧ ∀ K, IsCompact K → K ⊆ {1}ᶜ → ∃ n, K ⊆ R n := by
  have := (isOpen_compl_singleton (x := (1 : Z))).locallyCompactSpace
  let R := CompactExhaustion.choice ({1}ᶜ : Set Z)
  refine ⟨fun n => Subtype.val '' R n, fun _ _ l => image_mono (R.subset l), fun n => ⟨(R.isCompact n).image continuous_subtype_val, Subtype.coe_image_subset ..⟩,
    fun K k s => (R.exists_superset_of_isCompact (IsInducing.subtypeVal.isCompact_preimage' k (by rwa [Subtype.range_coe]))).imp
      fun n h z m => ⟨⟨z, s m⟩, h m, rfl⟩⟩

variable {L : Lin} [World L] [Sheaves L] [Places L]

theorem locLen_sup_add_inf {F G : L.Sheaf Unit} (s : sat F ≤ sat G) :
    ∀ᵐ v, locLen (F ⊔ G) v + locLen (F ⊓ G) v = locLen F v + locLen G v := by
  have prod (F : L.Sheaf Unit) : ∀ᵐ v, locLen (F.prod G) v = locLen F v + locLen G v := by
    filter_upwards [ae_integrableOn_tail F, ae_integrableOn_tail G] with v i j
    simp only [locLen, tail_prod, cork_prod_eq_add, add_sub_add_comm]; exact integral_add i j
  have ker : (F ⊓ G).prod G ⊓ .ker (.fst + .snd) = F.prod G ⊓ .ker (.fst + .snd) := by
    refine le_antisymm (by gcongr; simp) fun x ⟨⟨f, g⟩, k⟩ => ⟨⟨⟨f, ?_⟩, g⟩, k⟩
    exact show Mat.fst.app x ∈ G from eq_neg_of_add_eq_zero_left (show Mat.fst.app x + Mat.snd.app x = 0 by simpa using k) ▸ neg_mem (show Mat.snd.app x ∈ G from g)
  filter_upwards [locLen_exact (F := (F ⊓ G).prod G) (G := F.prod G) (.fst + .snd) (by gcongr; simp) (by simp [s]), prod F, prod (F ⊓ G)] with v h _ _
  rw [ker, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map, sup_eq_right.2 inf_le_right] at h; linarith

variable {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}

variable (c) in
theorem exists_bound (b : IsOpenProfile B) (q : IsOpenProfile C) (d : Disjoint (tsupport B) (tsupport C)) :
    (Crossing c.square 0 B C → c.square.cross 0 B C ≤ ∫ v, c.crossLen B C v) ∧
      ∃ P, Zeros.Within {1}ᶜ P ∧ ∀ᶠ α in c.square.thin, ∀ v a, 0 < c.crossTail B C v a → c.Vanishes P α v a := by
  obtain ⟨P, t, s, one⟩ := c.square.energy.exists_one_le ((IsCompact.inv b.4).mul q.4) (isOpen_compl_singleton (x := 1))
    (by rintro _ ⟨x, m, y, m', rfl⟩ e; exact d.notMem_of_mem_left m (inv_eq_of_mul_eq_one_right e ▸ m'))
  obtain ⟨x, hx⟩ := b.adj.3; obtain ⟨y, hy⟩ := q.3
  obtain ⟨r, hr⟩ := (IsCompact.inv b.4).bddAbove_image ((continuous_const (y := y)).div_exp continuous_id).continuousOn
  obtain ⟨m, p, z⟩ := exists_box_eq_zero c.square (max x r + 1)
  have w := (t.within s).smul (add_pos p one_pos).le
  obtain ⟨B₁, C₁, P₁, b₁, q₁, w, l, l', -, -, h, k⟩ := Inside.upper (c := c) (B := fun _ => x) (C := fun _ => y) ⟨w.isOpen,
    ⟨IsCompact.inv b.4, continuous_const, fun z => (b.adj.1 z).trans (hx ⟨z, rfl⟩)⟩, ⟨q.4, continuous_const, fun z => (q.1 z).trans (hy ⟨z, rfl⟩)⟩,
    fun a i b j => ⟨1, one_pos, c.square.box_le (le_sub_iff_add_le.2 (le_mul_of_one_le_right (by positivity) (one _ (mul_mem_mul i j)))) (by simp)
      (add_le_add (le_max_of_le_right (hr ⟨a, i, rfl⟩)) le_rfl) z⟩⟩ (w.4 · rfl)
  replace l : B ≤ B₁ := by
    suffices Z.adj B ≤ Z.adj B₁ by simpa using adj_mono this
    refine fun z => (em (z⁻¹ ∈ tsupport B)).elim (fun m => (hx ⟨z, rfl⟩).trans (l z m).le) fun m => le_of_eq_of_le ?_ (b₁.transpose.nonneg z)
    simp [Flow.adj, image_eq_zero_of_notMem_tsupport m]
  replace l' : C ≤ C₁ := fun z => (em _).elim (fun m => (hy ⟨z, rfl⟩).trans (l' z m).le) fun m => (image_eq_zero_of_notMem_tsupport m).trans_le (q₁.nonneg z)
  exact ⟨(h _ _ · l l'), P₁, w, k.mono fun α h v a p => h v a (p.trans_le (crossTail_mono b.profile q.profile b₁.self.profile q₁.self.profile l l'))⟩

theorem integral_crossLen (b : c.square.Fin B) (q : c.square.Fin C) (d : Disjoint (tsupport B) (tsupport C)) :
    Integrable (c.crossLen B C) ∧ ∫ v, c.crossLen B C v = c.square.cross 0 B C := by
  have h : Crossing c.square 0 B C := ⟨.zero, b, q, inf_eq_zero b.1.1 q.1.1 d⟩
  obtain ⟨F, l⟩ := (wide_gt (C := c.square) (mass (0 + B + C))).exists
  refine ⟨funext (width_mul_locLen_eq_crossLen F h l) ▸ (integrable_locLen _).const_mul _, le_antisymm ?_ ((exists_bound c b.1 q.1 d).1 h)⟩
  simp [← width_mul_locLen_eq_crossLen F h l, integral_const_mul, integral_locLen, ← (h.plain F l).2.1, F.width_pos]

theorem hid_sheaf_sup_eq_ht {k : ℕ} (a : c.square.Fin A) (b : c.square.Fin B) (q : c.square.Fin C) (d : Disjoint (tsupport B) (tsupport C))
    (m : mass (A + B + C) < k) : hid (sheaf (c.K k (A + B)) ⊔ sheaf (c.K k (A + C))) = ht (c.K k A) := by
  have h : Crossing c.square A B C := ⟨a, b, q, inf_eq_zero b.1.1 q.1.1 d⟩
  have K {φ} (f : c.square.Fin φ) (m : mass φ < k) : Bdl (c.K k φ) ∧ rk (c.K k φ) = k - mass φ ∧ ht (c.K k φ) = (k - mass φ) * comass φ + c.square.E φ :=
    ⟨by simpa using (c.square_fin_iff_subbundle f.1 m le_rfl).1 f, (c.rk_K f.profile k).trans (max_eq_left (sub_pos.2 m).le), by simpa using c.ht_K_eq_energy f m le_rfl⟩
  obtain ⟨-, _, _, _⟩ := h.masses
  have k₁ := K h.fin₁ (by linarith); have k₂ := K h.fin₂ (by linarith); have k₃ := K h.fin m
  have inf := h.sup_eq ▸ c.K_sup h.fin₁.profile h.fin₂.profile k
  have e v : locLen (sheaf (c.K k (A + B)) ⊔ sheaf (c.K k (A + C))) v = c.crossLen B C v := congrArg _ (funext fun x => by
    have := excAt_curve (c := c) a.profile b.profile q.profile (by rw [← mass_add a.profile (b.profile.sup q.profile), add_sup, h.sup_eq]; exact m.le) v x
    rw [excAt_eq_sub k₂.1 k₁.1, sup_comm, excess_eq_rank_sub_rank_inf₂, inf_comm, ← inf] at this
    linarith [k₂.2.1, k₃.2.1, mass_add a.profile b.profile])
  rw [hid, funext e, (integral_crossLen b q d).2, (cross_le a .zero b q d).antisymm (cross_le .zero a b q d), height_sheaf_sup k₁.1 k₂.1, ← inf,
    k₁.2.2, k₂.2.2, k₃.2.2, (K a (by linarith)).2.2]
  simp only [cross, mass_add, comass_add, h.fin₁.profile, a.profile, b.profile, q.profile]; ring

theorem ae_crossLen_add (h : Crossing c.square 0 B C) (h' : Crossing c.square 0 B C') :
    ∀ᵐ v, c.crossLen B (C + C') v = c.crossLen B C v + c.crossLen B C' v := by
  have k : Crossing c.square 0 B (C + C') := ⟨.zero, h.2, fin_add h.3 h'.3, funext fun z => by
    have a := congrFun h.4 z; have b := congrFun h'.4 z; simp only [Pi.inf_apply, Pi.add_apply, Pi.zero_apply] at *; grind⟩
  obtain ⟨F, l₁, l₂, l₃⟩ := ((wide_gt (C := c.square) (mass (0 + B + (C + C')))).and <| (wide_gt (mass (0 + B + C))).and (wide_gt (mass (C + B + C')))).exists
  have le := sheaf_mono (F.bundle_kernel_of_finite h.3) (F.K_anti h.3.profile k.3.profile (le_add_of_nonneg_right h'.3.1.1))
  filter_upwards [locLen_sup_add_inf (F := sheaf (F.K C)) (le_top.trans (k.plain F l₁).1.ge)] with v e
  rw [sup_left_comm, sup_eq_left.2 le, ← inf_sup_assoc_of_le _ le, ← sheaf_inf (F.bundle_kernel_of_finite h.3) (F.bundle_kernel_of_finite h.2), ← F.K_sup h.3.profile h.2.profile,
    show C ⊔ B = C + B by simpa [sup_comm B, add_comm B] using h.sup_eq, locLen_sheaf, zero_add] at e
  simp only [← width_mul_locLen_eq_crossLen F k l₁, ← width_mul_locLen_eq_crossLen F h l₂, ← width_mul_locLen_eq_crossLen F { h' with twist := h.3 } l₃, zero_add, ← e, mul_add]

variable (c) in
def Good (v : L.Place) : Prop := ∀ P, Zeros.Within {1}ᶜ P → ∃ᶠ α in c.square.thin, ∃ a ≥ 0, ¬c.Vanishes P α v a

variable (c) in
theorem exists_thin_seq : ∃ α : ℕ → Z → ℝ, (∀ n, IsProfile (α n)) ∧ Tendsto α atTop c.square.thin := by
  choose α h using fun n : ℕ => (c.square.eventually_diagonal n.one_div_pos_of_nat).exists
  exact ⟨α, (h · |>.1.1), c.square.hasBasis_thin.tendsto_right_iff.2 fun δ p =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds p)).mono fun n => (h n).mono⟩

variable (c) in
theorem ae_good : ∀ᵐ v, Good c v := by
  obtain ⟨R, -, k, all⟩ := exists_rings Z; obtain ⟨α, -, t⟩ := exists_thin_seq c
  choose Q q s one using fun n => c.square.energy.exists_one_le (k n).1 isOpen_compl_singleton (k n).2
  have this B C : ∀ᵐ v, Crossing c.square 0 B C → 0 < mass B → ∃ a ≥ 0, ¬c.Vanishes C B v a := eventually_imp_distrib_left.2 fun h => by
    obtain ⟨F, l⟩ := (wide_gt (C := c.square) (mass (0 + B + C))).exists
    filter_upwards [ae_tendsto_tail (sheaf (F.K (0 + B)) ⊔ sheaf (F.K (0 + C)))] with v t p
    obtain ⟨a, n, lt⟩ := ((eventually_ge_atTop 0).and (((tendsto_sub_nhds_zero_iff.2 t).const_mul F.width).eventually (gt_mem_nhds (by simpa using p)))).exists
    exact ⟨a + 1, by positivity, fun k => lt.ne ((width_mul_tail_sub_cork_eq_crossTail F h l v a).trans (k a ⟨n, lt_add_one a⟩))⟩
  filter_upwards [ae_all_iff.2 fun i : ℕ × ℕ × ℕ => this (α i.1) ((i.2.1 : ℝ) • Q i.2.2)] with v h P p
  obtain ⟨n, sub⟩ := all _ p.2 p.4; obtain ⟨x, le⟩ := p.isOpen.3
  have w := ((q n).within (s n)).smul ⌈x⌉₊.cast_nonneg
  refine t.frequently ((t.eventually (thin_within ((isClosed_tsupport _).compl_mem_nhds (w.4 · rfl)))).mono fun i ⟨w', f, m⟩ => ?_).frequently
  refine (h (i, _, n) ⟨.zero, f, ((q n).smul ⌈x⌉₊.cast_nonneg).1, inf_eq_zero w'.3 w.3 (disjoint_left.2 w'.4)⟩ m).imp fun a h =>
    ⟨h.1, fun k => h.2 (k.mono f.profile p.profile f.profile w.profile le_rfl fun z => ?_)⟩
  by_cases m : z ∈ tsupport P
  exacts [((le ⟨z, rfl⟩).trans (Nat.le_ceil x)).trans (le_mul_of_one_le_right (by simp) (one n z (sub m))), (image_eq_zero_of_notMem_tsupport m).trans_le (w.3 z)]

theorem exists_larger (w : Zeros.Within {1}ᶜ P) : ∃ Q, Zeros.Within {1}ᶜ Q ∧ ∀ z ∈ tsupport P, Q z = 1 :=
  let ⟨f, one, k, s, n⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen w.2 isOpen_compl_singleton w.4; ⟨f, ⟨f.2, k, (n · |>.1), s⟩, one⟩

variable (c) in
theorem inside_point (σ : Z) (p : IsOpenProfile P) (w : Zeros.Within U C) (l : ∀ y ∈ tsupport C, C y / Z.exp σ < P (σ * y)) :
    Inside c P {σ} 0 (tsupport C) C := ⟨p, ⟨isCompact_singleton, continuous_const, le_rfl⟩, ⟨w.2, w.1, w.3⟩, by
  rintro _ rfl y m; exact .symm (.of_lt (div_nonneg (w.3 y) (Z.exp_pos _).le) (l y m))⟩

namespace Good
variable (g : Good c v)
include g

theorem bounded (b : IsOpenProfile B) (q : IsOpenProfile C) (d : Disjoint (tsupport B) (tsupport C)) : ∃ a ≥ 0, ∀ᶠ v in 𝓝 v, c.crossTail B C v a = 0 := by
  obtain ⟨P, w, h⟩ := (exists_bound c b q d).2
  obtain ⟨α, ⟨a, n, k⟩, h, p, -⟩ := ((g P w).and_eventually (h.and (thin_within univ_mem))).exists
  exact ⟨a, n, mem_of_superset ((isClosed_vanishes p.profile w.profile a).compl_mem_nhds k) fun v k =>
    (not_lt.1 (mt (h v a) k)).antisymm (crossTail_nonneg b.profile q.profile)⟩

theorem add (b : IsOpenProfile B) (q : Zeros.Within (tsupport B)ᶜ C) (q' : Zeros.Within (tsupport B)ᶜ C') :
    c.crossLen B (C + C') v = c.crossLen B C v + c.crossLen B C' v := by
  have s := q.add q'
  obtain ⟨a, n, h⟩ := g.bounded b s.isOpen (disjoint_right.2 s.4)
  have eq {v B' D} (h : c.crossTail B (C + C') v a = 0) (p : IsProfile B') (d : IsProfile D) (l : B' ≤ B) (l' : D ≤ C + C') :=
    crossLen_eq p d (((crossTail_mono p d b.profile s.profile l l').trans h.le).antisymm (crossTail_nonneg p d))
  obtain ⟨f, x, hf⟩ := exists_inner c.square b; obtain ⟨k, y, hk⟩ := exists_inner c.square q.isOpen; obtain ⟨k', y', hk'⟩ := exists_inner c.square q'.isOpen
  rw [eq h.self_of_nhds x.2 s.profile le_rfl le_rfl, eq h.self_of_nhds x.2 y.2 le_rfl (le_add_of_nonneg_right q'.3),
    eq h.self_of_nhds x.2 y'.2 le_rfl (le_add_of_nonneg_left q.3)]
  refine tendsto_nhds_unique ((x.crossTo (y.add y') n v).congr fun i => ?_) ((x.crossTo y n v).add (x.crossTo y' n v))
  have co {D} (d : IsProfile D) := continuous_crossTo (c := c) (x.1 i) d n
  have cr {C D} (q : Zeros.Within (tsupport B)ᶜ C) (h : c.square.Fin D ∧ Within D C) : Crossing c.square 0 (f i) D :=
    ⟨.zero, (hf i).1, h.1, inf_eq_zero (x.1 i).1 h.1.1.1 (disjoint_of_within (hf i).2 h.2 (inf_eq_zero b.1 q.3 (disjoint_right.2 q.4)))⟩
  refine of_ae h (isClosed_eq (co ((y.add y').1 i)) ((co (y.1 i)).add (co (y'.1 i)))) ((ae_crossLen_add (cr q (hk i)) (cr q' (hk' i))).mono fun v e h => ?_)
  have l := (hf i).2.le b; have l₁ := (hk i).2.le q.isOpen; have l₂ := (hk' i).2.le q'.isOpen
  rwa [eq h (x.1 i) ((y.add y').1 i) l (add_le_add l₁ l₂), eq h (x.1 i) (y.1 i) l (le_add_of_le_of_nonneg l₁ q'.3),
    eq h (x.1 i) (y'.1 i) l (le_add_of_nonneg_of_le q.3 l₂)] at e

theorem smul (b : IsOpenProfile B) (q : Zeros.Within (tsupport B)ᶜ C) (n : 0 ≤ a) : c.crossLen B (a • C) v = a * c.crossLen B C v := by
  simpa using Zeros.linear_of_additive (f := fun t => c.crossLen B (t • C) v) (fun s p t p' => by simp only [add_smul, g.add b (q.smul p) (q.smul p')])
    (fun t p => crossLen_nonneg b.profile (q.smul p).profile) n

theorem converges (w : Zeros.Within {1}ᶜ P) : ∃ x, Tendsto (fun α => c.crossLen α P v / mass α) c.square.thin (𝓝 x) := by
  have ev {P} (w : Zeros.Within {1}ᶜ P) := thin_within (c := c) ((isClosed_tsupport P).compl_mem_nhds (w.4 · rfl))
  have key {P P'} (w : Zeros.Within {1}ᶜ P) (w' : Zeros.Within {1}ᶜ P') (l : ∀ y ∈ tsupport P, P y < P' y) :
      ∃ s ∈ c.square.thin, ∀ α ∈ s, ∀ β ∈ s, c.crossLen α P v / mass α ≤ c.crossLen β P' v / mass β := by
    obtain ⟨B₁, C₁, P₁, b, q, p, l₁, l₂, l₃, -, -, h⟩ := (inside_point c 1 w'.isOpen w (by simpa)).upper (w'.4 · rfl)
    refine ⟨_, (ev w').and (h.and (thin_le b.2 b.nonneg (by simpa [Flow.adj] using l₁))), fun α ⟨⟨_, f, m⟩, _, le⟩ β ⟨⟨s, f', m'⟩, h, _⟩ => ?_⟩
    obtain ⟨a, -, z⟩ := g.bounded f'.1 w'.isOpen (disjoint_left.2 s.4)
    refine (div_le_iff₀ m).2 (crossLen_le f.profile w.profile (div_nonneg (crossLen_nonneg f'.profile w'.profile) m'.le)
      (le_antisymm (le_of_not_gt fun pos => ?_) (crossTail_nonneg f.profile w.profile)))
    obtain ⟨x, lt, pos⟩ := exists_gt_crossTail f.profile w.profile pos
    exact ((div_lt_iff₀ m').1 lt).not_ge (((h v x (pos.trans_le (crossTail_mono f.profile w.profile b.self.profile q.self.profile le
      (Within.le ⟨w.profile, w.1, l₂⟩ q.self.isOpen)))).mono f'.profile p.profile f'.profile w'.profile le_rfl l₃).le_crossLen f'.profile w'.profile z.self_of_nhds)
  obtain ⟨Q, q, one⟩ := exists_larger w; obtain ⟨R, r, one'⟩ := exists_larger q
  obtain ⟨s, m, h⟩ := key q (q.add r) fun y m => by simp [one' y m]
  obtain ⟨β, b⟩ := Filter.nonempty_of_mem m
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε p => ?_⟩)
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt p (c.crossLen β (Q + R) v / mass β)
  obtain ⟨t, m', k⟩ := key w (w.add (q.smul p.le)) fun y m => by simp [one y m, p]
  have m := inter_mem m' (inter_mem m ((ev w).and (ev q)))
  suffices ∀ α ∈ _, ∀ α' ∈ _, c.crossLen α P v / mass α - c.crossLen α' P v / mass α' < ε from
    ⟨_, image_mem_map m, forall_mem_image.2 fun α i => forall_mem_image.2 fun α' j => abs_sub_lt_iff.2 ⟨this α i α' j, this α' j α i⟩⟩
  intro α i α' ⟨j, j', ⟨x, f, _⟩, y, _⟩
  have q := q.mono (subset_compl_comm.1 y.4)
  grw [k α i.1 α' j, g.add f.1 (w.mono (subset_compl_comm.1 x.4)) (q.smul p.le), g.smul f.1 q p.le, add_div, add_sub_cancel_left, mul_div_assoc, h α' j' β b]
  linarith

theorem exists_limit : ∃ κ, c.IsLimit v κ := by
  choose! φ t using fun P => g.converges (P := P)
  have ev {P} (w : Zeros.Within {1}ᶜ P) := thin_within (c := c) ((isClosed_tsupport P).compl_mem_nhds (w.4 · rfl))
  obtain ⟨κ, r, e⟩ := Zeros.riesz isOpen_compl_singleton (φ := φ) (fun P Q p q => tendsto_nhds_unique_of_eventuallyEq (t _ (p.add q)) ((t P p).add (t Q q)) (by
      filter_upwards [ev p, ev q] with α x y
      rw [g.add x.2.1.1 (p.mono (subset_compl_comm.1 x.1.4)) (q.mono (subset_compl_comm.1 y.1.4)), add_div]))
    fun P p => ge_of_tendsto (t P p) ((ev p).mono fun α x => div_nonneg (crossLen_nonneg x.1.profile p.profile) x.2.2.le)
  exact ⟨κ, r, fun b q => (g.bounded b.isOpen q.isOpen (disjoint_right.2 q.4)).imp fun _ h => h.2.self_of_nhds, fun p => e _ p ▸ t _ p⟩

end Good

theorem Inside.vanishes (h : Inside c P K B K' C) (one : 1 ∉ K') : ∃ B₁, c.square.energy.Tame B₁ ∧ (∀ x ∈ K, B x < B₁ x) ∧
    ∀ v κ, c.IsLimit v κ → c.Vanishes P B₁ v (∫ y in K', C y ∂κ) := by
  obtain ⟨B₁, C₁, b, q, l, l', k⟩ := h.lower one
  refine ⟨B₁, b, l, fun v κ lim => .of_le (a := ∫ y, C₁ y ∂κ) (.of_lt fun a m => ?_) ?_⟩
  · obtain ⟨α, k, lt, w, -, p⟩ := (k.and <| ((lim.tendsto q).eventually (lt_mem_nhds m.2)).and (thin_within univ_mem)).exists
    exact k v a ((crossTail_nonneg w.profile q.profile).lt_of_ne' fun z => ((lt_div_iff₀ p).1 lt).not_ge (crossLen_le w.profile q.profile m.1.le z))
  · exact (integral_mono_of_nonneg (.of_forall h.right.2.2) (lim.radon.integrable q).integrableOn
      (ae_restrict_of_forall_mem h.right.1.measurableSet (l' · · |>.le))).trans (setIntegral_le_integral (lim.radon.integrable q) (.of_forall q.3))

theorem Inside.bound (h : Inside c P K B K' C) (one : 1 ∉ tsupport P) : ∃ B₁ C₁, c.square.energy.Tame B₁ ∧ c.square.energy.Tame C₁ ∧
    (∀ x ∈ K, B x < Z.adj B₁ x) ∧ (∀ y ∈ K', C y < C₁ y) ∧ B₁ ⊓ C₁ = 0 ∧ c.square.cross 0 B₁ C₁ ≤ (∫ v, c.crossLen B₁ C₁ v) ∧
    ∀ v κ, c.IsLimit v κ → c.crossTail B₁ C₁ v (∫ z, P z ∂κ) = 0 := by
  obtain ⟨B₁, C₁, P₁, b, q, p, l₁, l₂, l₃, z, hid, k⟩ := h.upper one
  refine ⟨B₁, C₁, b, q, l₁, l₂, z, hid _ _ ⟨.zero, b.1, q.1, z⟩ le_rfl le_rfl,
    fun v κ lim => le_antisymm (le_of_not_gt fun pos => ?_) (crossTail_nonneg b.self.profile q.self.profile)⟩
  obtain ⟨a, lt, pos⟩ := exists_gt_crossTail b.self.profile q.self.profile pos
  replace lt := (integral_mono (lim.radon.integrable p) (lim.radon.integrable_open h.1 one) l₃).trans_lt lt
  obtain ⟨α, k, lt, w, -, m⟩ := (k.and <| ((lim.tendsto p).eventually (gt_mem_nhds lt)).and
    (thin_within ((isClosed_tsupport _).compl_mem_nhds (p.4 · rfl)))).exists
  obtain ⟨x, z⟩ := lim.bounded (w.mono (subset_univ _)) (p.mono (subset_compl_comm.1 w.4))
  exact ((div_lt_iff₀ m).1 lt).not_ge ((k v a pos).le_crossLen w.profile p.profile z)

variable (c) in
theorem exists_squeeze (σ : Z) (w : Zeros.Within U C) (p : Zeros.Within {1}ᶜ P) (p' : Zeros.Within {1}ᶜ P')
    (l : ∀ y ∈ tsupport P, P y < Z.exp σ * C (σ * y)) (l' : ∀ y ∈ tsupport C, Z.exp σ * C y < P' (σ⁻¹ * y)) :
    ∃ A, c.square.energy.Tame A ∧ 0 < A σ ∧ ∀ B, IsProfile B → B ≤ A → ∀ v κ, c.IsLimit v κ →
      c.Vanishes C B v (∫ z, P z ∂κ) ∧ c.crossTail B C v (∫ z, P' z ∂κ) = 0 := by
  obtain ⟨A, a, l₁, h⟩ := (inside_point c σ w.isOpen p fun y m => (div_lt_iff₀' (Z.exp_pos σ)).2 (l y m)).vanishes (p.4 · rfl)
  obtain ⟨A', C₁, a', q, l₂, l₃, -, -, k⟩ := (inside_point c σ⁻¹ p'.isOpen w (by simpa [mul_comm] using l')).bound (p'.4 · rfl)
  refine ⟨_, a.inf a', lt_min (l₁ σ rfl) (by simpa [Flow.adj, Z.exp_pos] using l₂), fun B b l v κ lim => ⟨?_, ?_⟩⟩
  · rw [← setIntegral_tsupport]; exact (h v κ lim).mono a.self.profile w.profile b w.profile (l.trans inf_le_left) le_rfl
  · exact ((crossTail_mono b w.profile a'.self.profile q.self.profile (l.trans inf_le_right) (Within.le ⟨w.profile, w.1, l₃⟩ q.self.isOpen)).trans
      (k v κ lim).le).antisymm (crossTail_nonneg b w.profile)

end GaussianFoundations.Crossings
