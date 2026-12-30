import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.ColumnAction
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Colength

noncomputable section
namespace RankTwoForms.Prevaluation
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Topology Maass.Reduction.ValuationRanks.Valuations
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap ker map_mono comap_mono
open Maass.Adic (Scalars)
open MeasureTheory
open Set (Ioi)

variable {L : Lin} [Tensor L] [Complete L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {s t c : ℝ} {ϖ : Prevaluation L} {X Y Z : ϖ.Mod ι}

def Gens (Y Z : ϖ.Mod ι) (c : ℝ) : Prop := ∃ (μ : Type) (_ : Finite μ) (a : L.Map μ ι), rk a.range ≤ c ∧ Has Y a ∧ Y ≤ ϖ.cols a ⊔ Z

def length (Y Z : ϖ.Mod ι) : ℝ := ∫ t in Ioi 0, sInf {c | Gens (ϖ.twist t Y) Z c}

theorem length_nonneg : 0 ≤ length Y Z := integral_nonneg fun _ => Real.sInf_nonneg fun _ ⟨_, _, _, h, _⟩ => (rk_nonneg _).trans h

theorem cols_comp (f : L.Map ι κ) (a : L.Map μ ι) : ϖ.cols (f.comp a) = (ϖ.act f).image (ϖ.cols a) := by simp [cols, act]

theorem gens_image {f : L.Map κ ι} {Y} : Gens ((ϖ.act f).image Y) Z c ↔ Gens Y ((ϖ.act f).preimage Z) c := by
  have e {μ : Type} [Finite μ] (a : L.Map μ κ) : (ϖ.act f).image Y ≤ ϖ.cols (f.comp a) ⊔ Z ↔ Y ≤ ϖ.cols a ⊔ (ϖ.act f).preimage Z := by
    rw [cols_comp, Lin.Map.image_le_iff]; generalize ϖ.act f = f, ϖ.cols a = A
    congr! 1
    refine le_antisymm (fun x m => ?_) (sup_le (Lin.Map.image_le_iff.1 le_sup_left) (f.preimage_mono le_sup_right))
    obtain ⟨_, n, z, hz, e⟩ := mem_sup.1 (Lin.Map.mem_preimage.1 m); obtain ⟨y, hy, rfl⟩ := Lin.Map.mem_image.1 n
    exact mem_sup.2 ⟨y, hy, x - y, by simpa [← e], by simp⟩
  refine ⟨fun ⟨μ, _, a, r, m, l⟩ => ?_, fun ⟨μ, _, a, r, m, l⟩ => ⟨μ, ‹_›, _, (rk_comp_le_right f a).trans r, has_image.2 ⟨a, m, rfl⟩, (e a).2 l⟩⟩
  obtain ⟨p, i, h, k⟩ := ϖ.exists_support a; obtain ⟨b, n, rfl⟩ := has_image.1 m
  exact ⟨μ, ‹_›, _, (rk_comp_le_right b p).trans (k.trans r), n.comp i, (e _).1 (by rwa [← Lin.Map.comp_assoc, h])⟩

theorem length_image (f : L.Map κ ι) (Y) : length ((ϖ.act f).image Y) Z = length Y ((ϖ.act f).preimage Z) := by simp only [length, twist_image, gens_image]
theorem length_map (f : Mat κ ι) (Y : ϖ.Mod κ) : length (Y.map f) Z = length Y (Z.comap f) := by simpa [act] using length_image (Z := Z) (.ofMat f) Y

theorem length_inf : length Y (Y ⊓ Z) = length Y Z := setIntegral_congr_fun measurableSet_Ioi fun t p => by
  have l := twist_le (Y := Y) p.out.le
  refine congrArg _ (Set.ext fun c => exists₃_congr fun _ _ a => and_congr_right' (and_congr_right fun m => ?_))
  rw [inf_comm, ← sup_inf_assoc_of_le _ (cols_le.2 (m.mono l)), le_inf_iff, and_iff_left l]

theorem length_sup : length (Y ⊔ Z) Z = length Y Z := by
  have : Y.prod Z ⊓ Z.comap (.fst + .snd) = Y.prod Z ⊓ Z.comap .fst := by ext; simp +contextual [add_mem_cancel_right]
  rw [Lin.Sub.sup_eq_map, length_map, ← length_inf, this, length_inf, ← length_map]
  congr 1; ext; simpa only [mem_map_fst, rel_prod] using ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, zero_mem _⟩⟩

theorem length_move (g) : length (ϖ.move g Y) (ϖ.move g Z) = length Y Z := by
  have k (g) {Y Z : ϖ.Mod ι} {c} : Gens Y Z c → Gens (ϖ.move g Y) (ϖ.move g Z) c := fun ⟨μ, _, a, r, m, l⟩ =>
    ⟨μ, ‹_›, _, by simpa using ((perm g).rk_eq _).trans_le r, has_move.2 m, by rw [← move_cols, ← Hom.map_sup]; exact Lax.mono _ l⟩
  have e (t) : ϖ.twist t (ϖ.move g Y) = ϖ.move g (ϖ.twist t Y) :=
    has_ext ((onMap_perm_surjective g).forall.2 fun _ => by simp only [has_twist, has_move, ← perm_smul])
  simp only [length, e]; congr! 5; exact ⟨fun h => by simpa only [move_inv] using k g⁻¹ h, k g⟩

theorem gens_plain : Gens ϖ.plain Z c ↔ Nat.card ι - rk (ϖ.fib Z) ≤ c := by
  refine ⟨fun ⟨μ, _, a, r, m, l⟩ => ?_, fun l => ?_⟩
  · obtain ⟨_, b, ⟨n, hb⟩, e⟩ := has_sup.1 ((has_plain.2 .one).mono l); obtain ⟨u, hu, rfl⟩ := has_image.1 n
    obtain ⟨g, h⟩ := exists_value ((has_plain.1 m).comp (has_plain.1 hu))
    have : g.ker ≤ ϖ.fib Z := fun x m => hb.le_fib (eq_sub_of_add_eq' e ▸ HasValue.one.sub h) (Lin.Map.mem_image.2 ⟨x, by simpa using m⟩)
    linarith [rk_mono this, g.rk_ker_add_range, h.rk_le, rk_comp_le_left a u]
  obtain ⟨A, m, e⟩ := exists_has_proj Z
  have p := ϖ.isProj A; generalize ϖ.proj A = q at m p; rw [← e, Spec.rk_eq] at l
  refine ⟨ι, ‹_›, 1 - q, ?_, has_plain.2 (.sub .one p.pol), le_of_has fun a h =>
    has_sup.2 ⟨_, _, ⟨has_image.2 ⟨a, h, rfl⟩, m.comp (has_plain.1 h)⟩, by ext; simp⟩⟩
  linarith [(1 - q).rk_ker_add_range, rk_mono (show A ≤ (1 - q).ker from fun u m => by simp [p.fix m])]

theorem length_plain : length ϖ.plain Z = ∫ t in Ioi 0, (Nat.card ι - rk (ϖ.fib (ϖ.twist (-t) Z))) := by
  simp only [length, twist_eq (Y := ϖ.plain), gens_image, preimage_smul, gens_plain, Set.Ici_def, csInf_Ici]

theorem r_le_lead (a : L.Map κ ι) : ϖ.r t a ≤ rk (ϖ.fib (ϖ.twist (-t) (ϖ.cols a))) := by
  rw [twist_cols, cols_eq_via, fib_via, show ϖ.r t a = pol ϖ.val (ϖ (-t) • a) by simp [← r_at_zero]]
  exact rk_mono fun _ m => mem_map_snd.2 ⟨0, mem_poles.1 m⟩

theorem lead_le_r (a : L.Map κ ι) (l : s < t) : rk (ϖ.fib (ϖ.twist (-s) (ϖ.cols a))) ≤ ϖ.r t a := by
  obtain ⟨_, _, b, g, m, h, e⟩ := exists_value_fib (ϖ.cols (ϖ (-s) • a)); obtain ⟨u, i, rfl⟩ := has_image.1 m
  rw [twist_cols, ← e]; simpa using (ϖ.rk_value_le h (sub_pos.2 l)).trans (ϖ.r_comp_right _ (has_plain.1 i))

theorem ae_lead (a : L.Map κ ι) : ∀ᵐ t, rk (ϖ.fib (ϖ.twist (-t) (ϖ.cols a))) = ϖ.r t a :=
  ae_eq_of_interlace (ϖ.monotone_r a) fun _ _ l => ⟨(ϖ.r_mono a l.le).trans (r_le_lead a), lead_le_r a l⟩

theorem length_plain_cols (a : L.Map ι ι) : length ϖ.plain (ϖ.cols a) = ϖ.colen a :=
  length_plain.trans (setIntegral_congr_ae measurableSet_Ioi ((ae_lead (ϖ := ϖ) a).mono fun _ e _ => by rw [e]))

theorem length_cols {a : L.Map κ ι} (i : ϖ.Integral a) (p : 0 ≤ c) : length (ϖ.cols a) (ϖ.twist c ϖ.plain) = ∫ t in 0..c, ϖ.r t a := by
  have e (t) : Nat.card κ - rk (ϖ.fib ((ϖ.act a).preimage (ϖ.twist t ϖ.plain))) = ϖ.r t a := by
    rw [show (ϖ.act a).preimage (ϖ.twist t ϖ.plain) = (ϖ.act ((ϖ t)⁻¹ • a)).preimage ϖ.plain from has_ext (by simp [has_twist]),
      Lin.Map.preimage, ← Hom.map_graph, ← relImage_relSymm, ← Hom.map_relSymm, relImage_plain, fib_via, Spec.map_relSymm, ← relImage_top,
      relImage_relSymm, relPreimage_top, r, pol_eq]
  simp only [length_image, length_plain, twist_preimage, twist_twist, e, neg_add_eq_sub]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := .Ioc 0 c) measurableSet_Ioi (fun _ h => h.1) fun t m => ϖ.r_of_nonpos i (by grind),
    ← intervalIntegral.integral_of_le p, intervalIntegral.integral_comp_sub_left (ϖ.r · a)]; simp

theorem exists_cols (l : Y ≤ ϖ.plain) : ∃ a : L.Map ι ι, ϖ.Integral a ∧ ϖ.cols a = Y := by
  obtain ⟨a, A, rfl⟩ := exists_generator Y
  have p := ϖ.isProj A
  have : ϖ.r 1 (ϖ.proj A) ≤ 0 := has_plain.1 ((has_sub.2 fun w => smul_mem _ (p.mem w)).mono (le_sup_right.trans l))
  rw [ϖ.r_proj p.pol (fun _ => p.fix (p.mem _)) one_pos, p.range] at this
  exact ⟨a, has_plain.1 (cols_le.1 (le_sup_left.trans l)), by simp [rk_eq_zero.1 (this.antisymm (rk_nonneg _))]⟩

theorem card_le_r {a : L.Map ι ι} (l : ϖ.twist t ϖ.plain ≤ ϖ.cols a) : Nat.card ι ≤ ϖ.r (t + 1) a := by
  refine le_trans ?_ ((rk_mono (ϖ.fib.mono (Lax.mono _ l))).trans (lead_le_r a (lt_add_one t)))
  rw [twist_twist, neg_add_cancel, twist_zero, ← top_inf_eq ϖ.plain, fib_inf_plain]; simp

theorem exists_presentation (l : Z ≤ X) (w : ∃ t, ϖ.twist t X ≤ Z) : ∃ t > 0, ∃ P : ϖ.Mod ι → ϖ.Mod ι, Monotone P ∧ P X = ϖ.plain ∧ ϖ.twist t ϖ.plain ≤ P Z ∧
    Set.SurjOn P (.Icc Z X) (.Icc (P Z) ϖ.plain) ∧ ∀ {Y Y'}, Z ≤ Y → Y ≤ X → Z ≤ Y' → length Y Y' = length (P Y) (P Y') := by
  obtain ⟨t, p, w⟩ : ∃ t > 0, ϖ.twist t X ≤ Z := let ⟨t, w⟩ := w; ⟨|t| + 1 + t, by grind, twist_twist.ge.trans ((twist_le (by positivity)).trans w)⟩
  obtain ⟨a, A, e⟩ := exists_generator X
  have g : ϖ.cols a ⊔ Z = X := le_antisymm (sup_le (le_sup_left.trans e.le) l)
    (e.ge.trans (sup_le_sup_left (twist_sub.ge.trans ((Lax.mono _ (le_sup_right.trans e.le)).trans w)) _))
  have le := le_sup_left.trans g.le
  refine ⟨t, p, fun Y => ϖ.plain ⊓ (ϖ.act a).preimage Y, fun _ _ _ => by dsimp only; gcongr, inf_eq_left.2 (Lin.Map.image_le_iff.1 le),
    le_inf (twist_le p.le) (Lin.Map.image_le_iff.1 (twist_image.ge.trans ((Lax.mono _ le).trans w))), fun M m => ?_, fun {Y Y'} z x z' => ?_⟩
  · refine ⟨(ϖ.act a).image M ⊔ Z, ⟨le_sup_right, sup_le ((Lin.Map.image_mono _ m.2).trans le) l⟩,
      le_antisymm (fun x h => ?_) (le_inf m.2 (Lin.Map.image_le_iff.1 le_sup_left))⟩
    obtain ⟨_, n, z, hz, e⟩ := mem_sup.1 (Lin.Map.mem_preimage.1 h.2); obtain ⟨y, hy, rfl⟩ := Lin.Map.mem_image.1 n
    simpa using add_mem hy (m.1 (mem_inf.2 ⟨sub_mem (mem_inf.1 h).1 (m.2 hy), by simpa [← e]⟩))
  rw [← length_inf (Y := _ ⊓ _), ← inf_inf_distrib_left, ← inf_assoc, length_inf, ← length_image, Lin.Map.image_inf_preimage, ← length_sup, ← length_sup (Y := _ ⊓ _)]
  have : Z ⊔ ϖ.cols a ⊓ Y = Y := by rw [← sup_inf_assoc_of_le _ z, sup_comm, g, inf_eq_right.2 x]
  congr 1; nth_rw 1 [← this]; rw [sup_comm Z, sup_assoc, sup_eq_right.2 z']

theorem length_add (z : Z ≤ Y) (y : Y ≤ X) (w : ∃ t, ϖ.twist t X ≤ Z) : length X Y + length Y Z = length X Z := by
  have x := z.trans y
  obtain ⟨t, -, P, m, top, low, -, e⟩ := exists_presentation x w
  obtain ⟨a, ha, ea⟩ := exists_cols ((m y).trans top.le); obtain ⟨b, -, eb⟩ := exists_cols ((m x).trans top.le)
  obtain ⟨b, hb, rfl⟩ := has_image.1 (cols_le.1 (eb.trans_le ((m z).trans ea.ge))); rw [has_plain] at hb
  have r := card_le_r (low.trans eb.ge)
  have : a.ker = ⊥ := rk_eq_zero.1 (by linarith [a.rk_ker_add_range, rk_nonneg a.ker, ϖ.r_le_rk (t + 1) a, ϖ.r_comp_right (b := a) (t + 1) hb])
  replace : (ϖ.act a).ker = ⊥ := by simpa using congrArg (ϖ.sub ·) this
  rw [e x le_rfl z, e z y le_rfl, e x le_rfl le_rfl, top, ← ea, ← eb, length_plain_cols, length_plain_cols, length_image, cols_comp, Lin.Map.preimage_image, this,
    sup_bot_eq, length_plain_cols, ϖ.colen_comp ha hb r]

theorem Proper.le_of_length (h : ϖ.Proper) (w : ∃ t, ϖ.twist t Y ≤ Z) (l : length Y Z ≤ 0) : Y ≤ Z := by
  obtain ⟨t, p, w⟩ : ∃ t > 0, ϖ.twist t Y ≤ Z := let ⟨t, w⟩ := w; ⟨|t| + 1 + t, by grind, twist_twist.ge.trans ((twist_le (by positivity)).trans w)⟩
  obtain ⟨a, A, rfl⟩ := exists_generator Y
  rw [Hom.map_sup, twist_sub, twist_image, sup_le_iff, Lin.Map.image_le_iff] at w
  obtain ⟨b, i, e⟩ := exists_cols (inf_le_left (b := (ϖ.act a).preimage Z)); obtain ⟨g, k⟩ := exists_value i
  rw [← length_sup, sup_assoc, sup_eq_right.2 w.2, length_sup, length_image, ← length_inf, ← e, length_plain_cols] at l
  have r := card_le_r ((le_inf (twist_le p.le) w.1).trans e.ge)
  have anti : Antitone fun s => Nat.card ι - ϖ.r s b := fun _ _ _ => by dsimp only; gcongr
  have pos (s) := sub_nonneg.2 (ϖ.r_le_card s b)
  have int : IntegrableOn (fun s => Nat.card ι - ϖ.r s b) (Ioi 0) := (anti.intervalIntegrable (a := 0) (b := t + 1)).1.of_forall_sdiff_eq_zero measurableSet_Ioi
    fun s m => (pos s).antisymm' (sub_nonpos.2 (r.trans (ϖ.r_mono _ (by grind))))
  have : Nat.card ι ≤ rk g.range := ge_of_tendsto (h.small k) <| eventually_nhdsWithin_of_forall fun s (p : 0 < s) => by
    have := ((setIntegral_ge_of_const_le_real measurableSet_Ioc (by simp) (fun u m => anti m.2) (anti.intervalIntegrable (μ := volume) (a := 0) (b := s)).1).trans
      (setIntegral_mono_set int (.of_forall pos) (.of_forall fun _ m => m.1))).trans l
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_left this (by simpa))
  obtain ⟨B, m, f⟩ := exists_has_proj (ϖ.cols b)
  obtain rfl : B = ⊤ := eq_of_le_of_rk_le le_top (by simpa [← f] using this.trans (rk_mono (has_cols.le_fib k)))
  rw [← cols_le, cols_proj, e] at m
  exact sup_le (Lin.Map.image_le_iff.2 (by simpa using m)) w.2

theorem length_map_lat (f : Mat ι κ) (A : L.Sub ι) (p : 0 < c) : length ((ϖ.sub A ⊓ ϖ.plain).map f) (ϖ.twist c ϖ.plain) = c * ϖ.test c f A := by
  have := length_cols ((Integral.ofMat f).comp (ϖ.isProj A).pol) p.le
  rw [cols_comp, cols_proj, act, Hom.onMap_ofMat, Lin.Map.image_ofMat] at this
  simp only [this, test, count_eq, rOn]
  rw [intervalIntegral.mul_integral_comp_mul_right (f := (ϖ.r · _))]; simp

theorem Saturated.exists_limit (h : ϖ.Saturated) {Y : ℕ → ϖ.Mod ι} (w : ∃ t, ϖ.twist t X ≤ Z) (y : ∀ n, Y n ∈ Set.Icc Z X)
    (c : Tendsto (fun n : ℕ × ℕ => length (Y n.1) (Y n.2)) atTop (𝓝 0)) :
    ∃ M ∈ Set.Icc Z X, Tendsto (fun n => length (Y n) M + length M (Y n)) atTop (𝓝 0) := by
  have x := (y 0).1.trans (y 0).2
  obtain ⟨t, p, P, mono, top, low, onto, e⟩ := exists_presentation x w
  have le {Y} (l : Y ≤ X) := (mono l).trans top.le
  let ℓ (N : ϖ.Mod ι) := length N (ϖ.twist t ϖ.plain)
  have diff {Y Y'} (y : Y ∈ Set.Icc Z X) (y' : Y' ∈ Set.Icc Z X) : length Y Y' = ℓ (P Y ⊔ P Y') - ℓ (P Y') := by
    rw [e y.1 y.2 y'.1, ← length_sup, eq_sub_iff_add_eq]
    exact length_add (low.trans (mono y'.1)) le_sup_right ⟨t, Lax.mono _ (sup_le (le y.2) (le y'.2))⟩
  let G (A : L.Sub (ι ⊕ ι)) : ϖ.Mod ι := (ϖ.sub A ⊓ ϖ.plain).map .snd
  have rep (Y) (l : Y ≤ X) : ∃ A, G A = P Y := by
    obtain ⟨a, i, e⟩ := exists_cols (le l)
    refine ⟨a.graph, e ▸ le_antisymm (le_of_has fun _ n => ?_) (cols_le.2 (has_map.2 ⟨.pair 1 a, ?_, by simp⟩))⟩
    · obtain ⟨b, m, rfl⟩ := has_map.1 n; rw [has_inf, has_sub, has_plain] at m
      exact has_image.2 ⟨_, has_plain.2 ((Integral.ofMat .fst).comp m.2), Lin.Map.ext fun w => by simpa using Lin.Map.mem_graph.1 (m.1 w)⟩
    · exact has_inf.2 ⟨has_sub.2 (by simp [Lin.Map.mem_graph]), has_plain.2 (.pair .one i)⟩
  have test (A B) : ℓ (G A ⊔ G B) = t * ϖ.test t (Mat.snd.comp (.fst + .snd)) (A.prod B) := by
    rw [← length_map_lat _ _ p, ← Lin.Sub.map_map, Lax.map_prod, show ((ϖ.sub A).prod (ϖ.sub B) ⊓ ϖ.plain) = (ϖ.sub A ⊓ ϖ.plain).prod (ϖ.sub B ⊓ ϖ.plain) by
      rw [← pow_plain (ι := ι ⊕ ι), ← pow_plain (ι := _ ⊕ _)]; ext; simp only [mem_inf, mem_prod, mem_pow]; rw [Sum.forall]; tauto,
      ← Lin.Sub.sup_eq_map, Lin.Sub.map_sup]
  choose! A a using rep
  obtain ⟨B, k⟩ := h (Mat.snd.comp (.fst + .snd)) (fun n => A (Y n)) (fun n => n.casesOn (A Z) fun n => A (Y n)) p
  replace k (m) := (k m).const_mul t
  simp only [← test, a _ (y _).2] at k
  obtain ⟨M, m, eM⟩ := onto (a := G B ⊔ P Z) ⟨le_sup_right, sup_le (map_le_iff.2 (le_of_has fun _ m =>
    has_comap.2 (has_plain.2 ((Integral.ofMat _).comp (has_plain.1 (has_inf.1 m).2))))) (le x)⟩
  have k₀ : Tendsto (fun n => ℓ (P (Y n))) (hyperfilter ℕ) (𝓝 (ℓ (P M))) := by simpa [a Z x, eM, mono (y _).1] using k 0
  have k₁ (j) : Tendsto (fun n => ℓ (P (Y n) ⊔ P (Y j))) (hyperfilter ℕ) (𝓝 (ℓ (P M ⊔ P (Y j)))) := by
    simpa [a _ (y j).2, eM, sup_assoc, mono (y _).1] using k (j + 1)
  refine ⟨M, m, tendsto_order.2 ⟨fun ε l => .of_forall fun _ => l.trans_le (add_nonneg length_nonneg length_nonneg), fun ε l => ?_⟩⟩
  obtain ⟨N, c⟩ := eventually_atTop_prod_self'.1 (c.eventually_le_const (u := ε / 3) (by positivity))
  filter_upwards [eventually_ge_atTop N] with j hj
  have : Tendsto (fun n => length (Y j) (Y n) + length (Y n) (Y j)) (hyperfilter ℕ) (𝓝 (length (Y j) M + length M (Y j))) := by
    simp only [diff (y _) (y _), diff (y j) m, diff m (y j), sup_comm (P (Y j))]; exact ((k₁ j).sub k₀).add ((k₁ j).sub_const _)
  exact (le_of_tendsto this (((eventually_ge_atTop N).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn =>
    add_le_add (c j hj n hn) (c n hn j hj))).trans_lt (by linarith)

end RankTwoForms.Prevaluation
