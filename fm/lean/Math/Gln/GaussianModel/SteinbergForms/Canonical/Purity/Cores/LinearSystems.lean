import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.FamilySections
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.SpannedFamilies

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
open HodgeMetricFramesVote (ev)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {I J ι μ α : Type} [Fintype I] [Fintype J] [Fintype ι] [Fintype μ] [Fintype α]
  {S U : Set Site} {A B : Y.Pt → K.Sub Unit} {f g : Y.Pt → Bop K} {D E : Filling.Divisor n} {e ε r : ℝ}

set_option linter.unusedSectionVars false

theorem rk_sup_add_rk_inf {κ : Type} [Finite κ] (X Z : K.Sub κ) : rk (X ⊔ Z) + rk (X ⊓ Z) = rk X + rk Z := by linarith [rk_sup_eq_dist X Z, dist_eq_rk X Z]

def Inside (B : Y.Pt → K.Sub Unit) (f : Y.Pt → Bop K) : Prop := (Y.gauss.mean fun y => exc (rg (f y)) (B y)) ≤ 0

namespace Inside

theorem mono (h : Inside A f) (l : ∀ y, A y ≤ B y) : Inside B f := (Weight.mono _ fun y => excess_mono₃ le_rfl (l y)).trans h

theorem mul (h : Inside B f) (g) : Inside B (f * g) := (Weight.mono _ fun _ => excess_mono₃ (Atom.operatorRange_mul_le ..) le_rfl).trans h

protected theorem perm (h : Inside B f) (σ : Equiv.Perm Site) : Inside (fun y => perm σ (B y)) (σ • f) := by
  simpa only [Inside, Pi.smul_apply, Atom.operatorRange_perm_smul, Emb.excess_hom_eq] using h

theorem range_le (h : Inside B f) (b : Fam Y U B) (p : Y.Acts D E f) : (Y.act D E f).range ≤ sections Y E B := by
  have m : f ∈ Y.ringOff Y.sites := ⟨⟨_, p.mem⟩, p.off⟩
  have l := image_le_iff.1 (excess_eq_zero₂.1 (le_antisymm (((SteinbergForms.Sections.reads_form m .top).1.excess_eq_gauss_mean b.reads).trans_le h) (exc_nonneg ..)))
  rw [← p.image_frame]
  refine image_le_iff.2 (le_trans ?_ ((b.reads.sections_preimage p).trans_le inf_le_right))
  simp [sections, (SteinbergForms.Sections.reads_form m b.reads).2.value_eq, top_unique l]

end Inside

theorem smul_eq_self {P : Type} {f : P → Bop K} {σ : Equiv.Perm Site} (o : ∀ y, (f y).On U) (fix : ∀ s ∈ U, σ s = s) : σ • f = f := funext fun y => (o y).fixed fix

theorem exists_sites {β : Type} [Countable β] {a : β → Y.Pt → Bop K} (m : ∀ j, a j ∈ Y.ring) (o : ∀ j, Off S (a j)) :
    ∃ U : Set Site, U.Countable ∧ Disjoint S U ∧ ∀ j y, (a j y).On U :=
  let ⟨U, u, k⟩ := Y.exists_sites m
  ⟨U \ S, u.mono Set.sdiff_subset, Set.disjoint_sdiff_right, fun j y => (k j y).inter (o j y)⟩

theorem exists_exact {D : J → Filling.Divisor n} {c : I → J → _} {θ} (b : Fam Y U B) (u : U.Countable) (d : Disjoint Y.sites U)
    (hc : ∀ i j, c i j ∈ Y.forms (E - D j) ∧ Off Y.sites (c i j)) (k : J)
    (h : ∀ δ > 0, ∃ s : J → _, (∀ j, Y.gauss.Integral (D j) (s j)) ∧ r ≤ Y.gauss.length 0 θ (s k) ∧ ∀ i, (Y.gauss.mean fun y => exc (rg ((∑ j, c i j * s j) y)) (B y)) ≤ δ) :
    ∃ s : J → _, (∀ j, s j ∈ Y.forms (D j)) ∧ r ≤ Y.gauss.length 0 θ (s k) ∧ ∀ i, Inside B (∑ j, c i j * s j) := by
  classical
  obtain ⟨V, v, dV, oV⟩ := exists_sites (a := fun p : I × J => c p.1 p.2) (fun _ => ⟨_, (hc ..).1⟩) fun _ => (hc ..).2
  have spans (m : ℕ) := Atom.exists_spanning (Generate.plain b u d).1 rfl (Nat.one_div_pos_of_nat (n := m))
  choose w _ ζ int near using spans
  obtain ⟨W, cW, oW⟩ := Y.exists_sites (a := ζ) fun m => ⟨_, (int m).1⟩
  obtain ⟨P⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := Bool) ((u.union v).union cW)
  obtain ⟨S, cS, dS, oS⟩ := exists_sites (Y := Y) (a := fun p : Bool ⊕ Bool => fun _ => p.elim P.u P.w) (fun _ => ⟨0, Y.const_mem _⟩)
    (Sum.rec (fun _ _ => P.on_u _) fun _ _ => P.on_w _)
  obtain ⟨y₀⟩ := Y.gauss.mean.nonempty
  let row (i) (_ : ℕ) (j) := (fun _ => P.w true) * c i j
  let rest (m) := -((fun _ => P.w false) * ζ m)
  have rank (i) (m : ℕ) {s : J → _} (o : ∀ j, Off S (s j)) :
      2 * Y.gauss.rank (∑ j, row i m j * s j - rest m) = Y.gauss.rank (ζ m) + Y.gauss.mean fun y => exc (rg ((∑ j, c i j * s j) y)) (rg (ζ m y)) := by
    rw [Frames.List.rank, Frames.List.rank, ← Weight.map_add, ← Weight.const_mul]
    refine Weight.congr _ fun y => ?_
    have := Atom.rank_halves (U := Sᶜ) { P with on_u l := by simpa using oS (.inl l) y₀, on_w l := by simpa using oS (.inr l) y₀ }
      (Off.sum (s := univ) (fun j _ => Off.mul (fun y => (oV (i, j) y).mono (by grind)) (o j)) y) ((oW m y).mono (by grind))
    have e := rk_sup_add_rk_inf (rg ((∑ j, c i j * s j) y)) (rg (ζ m y))
    rw [excess_eq_rank_sub_rank_inf₂, show (∑ j, row i m j * s j - rest m) y = P.w true * (∑ j, c i j * s j) y + P.w false * ζ m y by simp [row, rest, Finset.mul_sum, mul_assoc]]
    simp only [Bop.rank] at this ⊢; linarith
  have seq (m : ℕ) : ∃ s : J → _, (∀ j, Y.gauss.Integral (D j) (s j) ∧ Off S (s j)) ∧ r ≤ Y.gauss.length 0 θ (s k) ∧
      ∀ i, (Y.gauss.mean fun y => exc (rg ((∑ j, c i j * s j) y)) (B y)) ≤ 1 / (m + 1) := by
    obtain ⟨s, int, long, l⟩ := h _ (Nat.one_div_pos_of_nat (n := m))
    obtain ⟨σ, fix, o⟩ := Y.exists_fixing (a := s) (fun j => ⟨_, (int j).1⟩) (u.union v) cS (by grind)
    refine ⟨(σ • s ·), fun j => ⟨(int j).perm σ, o j⟩, by simpa, fun i => le_of_eq_of_le (Weight.congr _ fun y => ?_) (l i)⟩
    rw [← (perm σ).excess_hom_eq (X := rg ((∑ j, c i j * s j) y)), ← Atom.operatorRange_perm_smul, On.fixed (On.inl (b.on y)) fix]
    simp [Finset.smul_sum, fun j => ((oV (i, j) y).mono Set.subset_union_right).fixed fix]
  choose q hq long close using seq
  obtain ⟨φ, onto⟩ := exists_surjective_nat (Option (I × ℕ))
  obtain ⟨s, hs, lim⟩ := Y.gauss.exists_limit (c := fun m => (φ m).elim (Pi.single k 1) fun p => row p.1 p.2) (f := fun m => (φ m).elim 0 (rest ·.2)) (hyperfilter ℕ) cS hq
    (fun m j => by
      cases φ m; swap; · exact mul_mem ⟨0, Y.const_mem _⟩ ⟨_, (hc ..).1⟩
      obtain rfl | e := eq_or_ne j k <;> simp [*])
    fun m => by cases φ m; exacts [zero_mem _, neg_mem (mul_mem ⟨0, Y.const_mem _⟩ ⟨_, (int _).1⟩)]
  replace lim := (onto.forall (p := fun o => ∀ a b, Tendsto (fun m => Y.gauss.length a b (∑ j, o.elim (Pi.single k 1) (fun p => row p.1 p.2) j * q m j - o.elim 0 (rest ·.2)))
    (hyperfilter ℕ) (𝓝 (Y.gauss.length a b (∑ j, o.elim (Pi.single k 1) (fun p => row p.1 p.2) j * s j - o.elim 0 (rest ·.2)))))).2 lim
  have zero := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨s, (hs · |>.1.1), ge_of_tendsto' (by simpa [Pi.single_apply] using lim none 0 θ) long, fun i => ?_⟩
  refine ge_of_tendsto' (by simpa only [add_zero] using (zero.add zero).add zero) fun m => ?_
  have mem : ∑ j, row i m j * s j - rest m ∈ Y.ring :=
    sub_mem (sum_mem fun j _ => mul_mem (mul_mem ⟨0, Y.const_mem _⟩ ⟨_, (hc ..).1⟩) ⟨_, (hs j).1.1⟩) (neg_mem (mul_mem ⟨0, Y.const_mem _⟩ ⟨_, (int _).1⟩))
  have tri (X Z T : Y.Pt → K.Sub Unit) : (Y.gauss.mean fun y => exc (X y) (T y)) ≤ (Y.gauss.mean fun y => exc (X y) (Z y)) + Y.gauss.mean fun y => dist (Z y) (T y) :=
    (Weight.mono _ fun y => (excess_triangle₄ _ (Z y) _).trans (add_le_add le_rfl (excess_le_dist₂ ..))).trans (Weight.map_add ..).le
  have : Y.gauss.rank (∑ j, row i m j * s j - rest m) ≤ (Y.gauss.rank (ζ m) + 1 / (m + 1) + 1 / (m + 1)) / 2 := by
    refine le_of_tendsto (Y.gauss.tendsto_length mem.choose_spec 0) ((eventually_gt_atTop 0).mono fun t p => (div_le_iff₀' p).2 ?_)
    refine le_of_tendsto (lim (some (i, m)) 0 t) (((eventually_ge_atTop m).filter_mono Nat.hyperfilter_le_atTop).mono fun l le => (Y.gauss.length_le p.le _).trans ?_)
    rw [sub_zero]; refine mul_le_mul_of_nonneg_left ?_ p.le
    have a := tri (fun y => rg ((∑ j, c i j * q l j) y)) B fun y => rg (ζ m y)
    simp only [dist_comm (B _)] at a
    simp only [Option.elim]; linarith [rank i m (hq l · |>.2), near m, close l i, Nat.one_div_le_one_div (α := ℝ) le]
  linarith [rank i m (hs · |>.2), near m, tri (fun y => rg ((∑ j, c i j * s j) y)) (fun y => rg (ζ m y)) B]

theorem sections_top (D) : sections Y D (fun _ => ⊤) = Y.frame D := by simp [sections, Reads.top.value_eq]

theorem act_one_apply {x} (m : x ∈ Y.frame D) : Y.act D D 1 x = x := by
  obtain ⟨z, -, rfl⟩ := mem_image.1 m
  exact congr($((Frames.Acts.one (Y := Y.toFrames) (le_refl D)).comp_one) z)

set_option maxHeartbeats 600000 in
theorem exists_inside {d : J → Fin 2 → ℝ} {t} {c : I → J → _} (b : Fam Y U B) (u : U.Countable) (far : Disjoint Y.sites U) (hc : ∀ i j, Y.Acts (std n (d j)) (std n t) (c i j))
    (k : J) {Z : K.Sub (Fin (Y.dim (std n (d k))))} (p : 0 < ε)
    (h : ∀ z ∈ Z, ∃ x : ∀ j, Fin (Y.dim (std n (d j))) → K.M, x k = z ∧ (∀ j, x j ∈ Y.frame _) ∧ ∀ i, ∑ j, Y.act _ (std n t) (c i j) (x j) ∈ sections Y _ B) :
    ∃ s : J → _, (∀ j, s j ∈ Y.forms (std n (d j))) ∧ rk Z ≤ rk (Y.frame (std n (d k))) * Y.gauss.rank (s k) + ε ∧ ∀ i, Inside B (∑ j, c i j * s j) := by
  classical
  let w : J ⊕ I → Fin 2 → ℝ := Sum.elim d fun _ => t
  let A : J ⊕ I → Y.Pt → K.Sub Unit := Sum.elim (fun _ _ => ⊤) fun _ => B
  let a (i) : J ⊕ I → Y.Pt → Bop K := Sum.elim (c i) (if · = i then -1 else 0)
  have acts (i) : ∀ j, Y.Acts (std n (w j)) (std n t) (a i j) := Sum.rec (hc i) fun j => by
    change Y.Acts (std n t) _ (if j = i then -1 else 0); split; exacts [(Frames.Acts.one le_rfl).neg, .zero]
  obtain ⟨τ, int⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => Y.gauss.eventually_integral (acts i j).mem).exists
  let π (j) : K.Map (Σ j, Fin (Y.dim (std n (w j)))) (Fin (Y.dim (std n (w j)))) := .ofMat (.pull fun i => ⟨j, i⟩)
  let T := (inter fun j => (π j).preimage (sections Y _ (A j))) ⊓ inter fun i => (∑ j, (Y.act _ (std n t) (a i j)).comp (π j)).ker
  obtain ⟨X, eq⟩ := FilledFibreForms.exists_act_ball (lat_le_ball T).within
  have range : X.range = T := by simpa using congr(span $eq)
  have mem (x) : X x ∈ T := range.le (mem_image.2 ⟨x, mem_top, rfl⟩)
  have le (j) : ((π j).comp X).act (ball 0) ≤ lat (sections Y _ (A j)) := by
    rw [act_comp, eq]
    exact le_inf (span_le_iff.1 (by rw [span_act, span_lat]; exact image_le_iff.2 fun x m => mem_inter.1 m.1 j)) (by grw [lat_le_ball, act_ofMat, map_ball_le])
  have big : Z ≤ span (((π (.inl k)).comp X).act (ball 0)) := fun z m => by
    obtain ⟨x, rfl, fr, sec⟩ := h z m
    let y : ∀ j, Fin (Y.dim (std n (w j))) → K.M := Sum.rec x fun i => ∑ j, Y.act _ (std n t) (c i j) (x j)
    have e (j) : π j (fun p => y p.1 p.2) = y j := by simp [π]
    rw [act_comp, eq, span_act, span_lat]
    refine (mem_image (f := π (.inl k))).2 ⟨_, Lin.Sub.mem_inf.2 ⟨mem_inter.2 fun j => ?_, mem_inter.2 fun i => ?_⟩, e (.inl k)⟩
    · rw [mem_preimage, e]; cases j; exacts [(sections_top _).ge (fr _), sec _]
    simp only [mem_preimage, Lin.Map.sum_apply, Lin.Map.comp_apply, e, Lin.Sub.mem_bot]
    rw [Fintype.sum_sum_type, Fintype.sum_eq_single i fun j ne => by simp [a, ne]]
    change ∑ j, Y.act (std n (d j)) _ (c i j) (x j) + Y.act (std n t) _ (if i = i then -1 else 0) (∑ j, Y.act _ (std n t) (c i j) (x j)) = 0
    simp only [↓reduceIte]
    rw [(Frames.Acts.one le_rfl).act_neg, Lin.Map.neg_apply, act_one_apply (sec i).1, add_neg_cancel]
  have lat := (le (.inl k)).trans ((lat_mono inf_le_left).trans (Y.gauss_lattice _).ge)
  obtain ⟨θ, pθ, long⟩ := ((eventually_gt_atTop 0).and ((Y.gauss.tendsto_len_div lat.within).eventually_const_lt ((sub_lt_self _ p).trans_le (rk_mono big)))).exists
  obtain z | pos := (rk_nonneg (Y.frame (std n (d k)))).eq_or_lt
  · exact ⟨0, fun _ => zero_mem _, by grw [rk_mono (show Z ≤ Y.frame _ from fun z m => let ⟨_, e, f, _⟩ := h z m; e ▸ f k), ← z]; simpa using p.le, fun _ => by simp [Inside, rg, Lin.Map.range, excess_eq_zero₂.2 bot_le]⟩
  obtain ⟨s, m, l, ins⟩ := exists_exact (θ := θ) (r := (rk Z - ε) * θ / rk (Y.frame (std n (d k)))) b u far (fun i j => ⟨(hc i j).1, (hc i j).2⟩) k fun δ q => by
    obtain ⟨s, hs, r⟩ := Atom.exists_valued_std (d := w) (I := Option I) (F := (·.elim (std n (d k)) fun _ => std n t)) (c := (·.elim (Pi.single (.inl k) 1) fun i j => pw τ * a i j)) (A := A)
      (Option.rec (fun j => by obtain rfl | e := eq_or_ne j (.inl k); exacts [by simpa [w] using .one, by simpa [e] using .zero]) fun i j => ⟨int i j, .mul .pw (acts i j).2⟩)
      (Sum.rec (fun _ => .top) fun _ => Generate.plain b u far) q pθ _ le
    refine ⟨(s <| .inl ·), fun j => (hs (.inl j)).1, (div_le_iff₀' pos).2 (((lt_div_iff₀ pθ).1 long).le.trans ?_), fun i => le_trans (Y.gauss.mean.mono_ae ?_) (hs (.inr i)).2⟩
    · have r : len (Frames.rowImage (std n (w (.inl k))) (Pi.single (.inl k) 1) fun j => (π j).comp X) (twist θ (Y.gauss.lattice _)) ≤
        rk (Y.frame (std n (d k))) * Y.gauss.depth (std n (d k)) θ (∑ j, (Pi.single (.inl k) 1 : J ⊕ I → Y.Pt → Bop K) j * s j) := (r none).2
      rw [Frames.rowImage, Fintype.sum_eq_single (.inl k) fun _ h => by simp [h], Fintype.sum_eq_single (.inl k) fun _ h => by simp [h], Pi.single_eq_same, one_mul, act_comp,
        Y.act_self (lat.trans inf_le_left)] at r
      simpa [Frames.List.depth] using r
    have z : ∑ j, pw τ * a i j * s j =ᶠ[Y.large] 0 := Frames.List.Vanishes.eq_zero (v := Y.gauss.toList) (D := std n t) fun m => by
      refine Rat.cast_natCast (α := ℝ) m ▸ (r (some i)).1 m (le_of_eq_of_le ?_ bot_le)
      change (∑ j, (Y.act _ (std n t) (pw τ * a i j)).comp ((π j).comp X)).act _ = _
      refine (congrArg (Lin.Map.act · _) (Lin.Map.ext fun z => ?_)).trans (act_zero _)
      have := mem_inter.1 (mem z).2 i
      simp only [mem_preimage, Lin.Map.sum_apply, Lin.Map.comp_apply, Lin.Sub.mem_bot, (acts i _).act_power_mul, ← map_sum] at this ⊢
      simp [this]
    refine Y.gauss.ae_le (z.mono fun y z => le_of_eq (congrArg (exc · _) (congrArg rg (sub_eq_zero.1 ?_))))
    simp only [mul_assoc, ← Finset.mul_sum, Pi.mul_apply, Pi.zero_apply, Units.mul_right_eq_zero] at z
    simpa [a, ite_apply, sub_eq_add_neg] using z
  refine ⟨s, m, sub_le_iff_le_add.1 (le_of_mul_le_mul_right ?_ pθ), ins⟩
  grw [(div_le_iff₀' pos).1 l, Y.gauss.length_le pθ.le]; linarith

variable (Y) in
noncomputable abbrev acting (u t : Fin 2 → ℝ) (P : Matrix ι μ (Y.Pt → Bop K)) := Lin.Map.matrix fun i m => Y.act (std n u) (std n t) (P i m)

abbrev col {R : Type} (z : ι → R) : Matrix ι Unit R := .of fun i _ => z i

variable (Y) in
noncomputable def vol (u : Fin 2 → ℝ) : ℝ := rk (Y.frame (std n u))

theorem vol_pos {u : Fin 2 → ℝ} (p : ∀ k, 0 < u k) : 0 < vol Y u := Y.rk_frame_pos fun k => by simpa using p k

theorem vol_nonneg (u) : 0 ≤ vol Y u := rk_nonneg _

@[fun_prop] theorem continuous_vol : Continuous (vol Y) := by
  unfold vol; simp only [Y.rk_frame, volume, Filling.Divisor.deg_std]; fun_prop

@[gcongr] theorem vol_mono {u v} (l : u ≤ v) : vol Y u ≤ vol Y v := by
  simp only [vol, Y.rk_frame]; exact mul_le_mul_of_nonneg_left (Filling.Divisor.volume_le (by simpa)) Y.unit_pos.le

theorem exists_quotient {x u t} {z : α → ι → _} {P : Matrix ι μ _} (b : Fam Y U B) (c : U.Countable) (far : Disjoint Y.sites U)
    (hz : ∀ a i, Y.Acts (std n x) (std n t) (z a i)) (hP : ∀ i m, Y.Acts (std n u) (std n t) (P i m)) (p : 0 < ε)
    (h : ∀ a, exc (acting Y x t (col (z a))).range ((acting Y u t P).range ⊔ (sections Y _ B).right ι) ≤ e) :
    ∃ c ∈ Y.forms (std n x), vol Y x * (1 - Y.gauss.rank c) ≤ Fintype.card α * e + ε ∧
      ∃ F : α → μ → _, (∀ a m, F a m ∈ Y.forms (std n u)) ∧ ∀ a i, Inside B (z a i * c - ∑ m, P i m * F a m) := by
  classical
  let φ (a) := (acting Y x t (col (z a))).comp (.ofMat (.pull Prod.snd))
  let T := (acting Y u t P).range ⊔ (sections Y _ B).right ι
  obtain ⟨s, m, rank, ins⟩ := exists_inside (J := Option (α × μ)) (I := α × ι) (d := (·.elim x fun _ => u)) (t := t)
    (c := fun i j => j.elim (z i.1 i.2) fun j => if j.1 = i.1 then -P i.2 j.2 else 0) b c far
    (fun i => Option.rec (hz ..) fun j => by change Y.Acts (std n u) _ (ite ..); split; exacts [(hP ..).neg, .zero]) none
    (Z := (Y.frame (std n x) ⊓ inter fun a => (φ a).preimage T :)) p fun v m => by
      choose _ m₁ r m₂ eq using fun a => mem_sup.1 (mem_preimage.1 (mem_inter.1 m.2 a))
      choose F _ hF using fun a => mem_image.1 (m₁ a)
      refine ⟨Option.rec v fun j => Y.act (std n u) (std n u) 1 fun k => F j.1 (j.2, k), rfl, Option.rec m.1 fun _ => mem_image.2 ⟨_, mem_top, rfl⟩, fun ⟨a, i⟩ => ?_⟩
      convert mem_right.1 (m₂ a) i using 1
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      change Y.act (std n x) _ (z a i) v + ∑ b, ∑ m, Y.act (std n u) _ (if b = a then -P i m else 0) (Y.act (std n u) (std n u) 1 fun k => F b (m, k)) = _
      rw [Fintype.sum_eq_single a fun _ ne => by simp [ne], eq_sub_of_add_eq' (eq a), ← hF]
      have one (m x) := congr($((hP i m).comp_one) x)
      simp only [Lin.Map.comp_apply] at one
      have e (v k) : φ a v (i, k) = Y.act (std n x) _ (z a i) v k := by simp [φ]
      ext k; simpa [(hP i _).act_neg, one, sub_eq_add_neg] using (e v k).symm
  refine ⟨s none, m none, ?_, fun a m => s (some (a, m)), fun _ _ => m (some _), fun a i => ?_⟩
  · have l : exc (Y.frame (std n x)) (inter fun a => (φ a).preimage T) ≤ ∑ _ : α, e :=
      (excess_mono₃ (c := inter fun _ : α => ⊤) (by simp [SetLike.le_def]) le_rfl).trans ((excess_inter_le_sum ..).trans (Finset.sum_le_sum fun a _ => by
        grw [FilledFibreForms.excess_preimage₄, image_comp, ← h a]; exact excess_mono₃ (image_mono _ le_top) le_rfl))
    change rk (Y.frame (std n x) ⊓ _) ≤ vol Y x * _ + _ at rank
    rw [excess_eq_rank_sub_rank_inf₂, ← vol] at l; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at l; linarith
  convert ins (a, i) using 1
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_eq_single a fun _ ne => by simp [ne]]; simp [sub_eq_add_neg]

variable (Y ι) in
noncomputable def null (t z : Fin 2 → ℝ) (B : Y.Pt → K.Sub Unit) := (((Y.gauss.jet (std n t) (std n z)).preimage ((value Y B).pow _)).right ι)

theorem le_null (t z) : (sections Y (std n t) B).right ι ≤ null Y ι t z B := right_mono (inf_le_right.trans (iInf_le _ _))

theorem excess_null {u t} {P : Matrix ι μ _} (b : Fam Y U B) (h : ∀ i m, Y.Acts (std n u) (std n t) (P i m)) (z) :
    letI r := vol Y z * Y.gauss.mean fun y => exc (ev P y).range ((B y).pow ι)
    exc (acting Y u t P).range (null Y ι t z B) ≤ r ∧ (z ≤ u → exc (acting Y u t P).range (null Y ι t z B) = r) := by
  have m (i j) : P i j ∈ HodgeMetricFramesVote.all Y Y.sites := ⟨⟨_, (h i j).1⟩, (h i j).2⟩
  let φ := (Cover.Lengths.gaussValueMap Y P).left (Fin (Y.dim (std n z)))
  have comm : ((Y.gauss.jet (std n t) (std n z)).right ι).comp (acting Y u t P) = φ.comp ((Y.gauss.jet (std n u) (std n z)).right μ) := by
    have e (i j x) := congr($(Y.gauss.jet_act (std n z) (h i j).1 (h i j).2) x)
    simp only [Lin.Map.comp_apply] at e
    ext x ⟨i, k⟩
    have : (fun k => acting Y u t P x (i, k)) = ∑ j, Y.act (std n u) (std n t) (P i j) fun k => x (j, k) := by ext; simp
    simp only [Lin.Map.comp_apply, Lin.Map.right_apply, this]
    simp [e, φ, Cover.Lengths.gaussValueMap_apply, Reduction.ValuationRanks.Valuations.diag_apply]
  have eq : exc (acting Y u t P).range (null Y ι t z B) = exc (φ.image ((Y.gauss.jet (std n u) (std n z)).range.right μ)) (((value Y B).pow ι).left _) := by
    rw [show null Y ι t z B = ((Y.gauss.jet (std n t) (std n z)).right ι).preimage (((value Y B).pow ι).left _) by ext; simp [null],
      FilledFibreForms.excess_preimage₄, ← image_comp, comm, image_comp, ← Lin.Map.image_right, right_top]
  have full : exc (φ.image ((Y.gauss.jets (std n z)).right μ)) (((value Y B).pow ι).left _) = vol Y z * Y.gauss.mean fun y => exc (ev P y).range ((B y).pow ι) := by
    have a := Reads.top.image m; have c := b.reads.pow (ι := ι)
    rw [show (Y.gauss.jets (std n z)).right μ = tens ⊤ (Y.gauss.jets _) by simp [tens], Reads.top.image_jets _ m, ← a.excess_eq_gauss_mean c, vol, ← a.excess_tensor_jets _ c, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
    congr 2; simp only [tens]; ac_rfl
  rw [eq, ← full]
  refine ⟨excess_mono₃ (image_mono _ (right_mono (Y.gauss.range_le ..))) le_rfl, fun l => ?_⟩
  have := congr(span $(Y.gauss.onto (D := std n u) (E := std n z) (by simpa)))
  rw [span_act, Y.gauss.span_lattice, Y.gauss.image_jet] at this
  rw [this]; simp

end SteinbergForms.Canonical.Folding.Cores
