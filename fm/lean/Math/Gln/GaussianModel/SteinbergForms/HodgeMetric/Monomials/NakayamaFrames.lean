import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.MonomialNets

namespace SteinbergForms.Cover.Monomials
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Levels
open SteinbergRankThree (Bop)
open Filling.Divisor (poles deg volume)
open Flags (share)

variable {K : Lin} [Tensor K] [ValuedField K] {r s t θ : ℝ}

section
variable {ι κ J : Type} [Finite ι] [Finite κ] {X Y Z N : K.Mod ι}

theorem gens_act_eq (f : K.Map ι κ) (M : K.Mod ι) (Z) : gens (f.act M) Z = gens M (f.submodulePreimage Z) := gens_eq_of_len fun t _ => by
  rw [SteinbergRankThree.len_act_eq .., ← act_twist]
  congr 1; ext x
  simp only [mem_preact, Lin.Sub.mem_sup, mem_act]
  exact ⟨fun ⟨z, m, _, ⟨y, k, rfl⟩, e⟩ => ⟨x - y, by simpa [← e], y, k, by simp⟩, fun ⟨z, m, y, k, e⟩ => ⟨_, m, _, ⟨y, k, rfl⟩, by simp [← e]⟩⟩

theorem gens_add_gens (x : X ≤ N) (y : Y ≤ N) (T) (w : N ≲ ball 0) : gens X (Y ⊔ T) + gens Y (X ⊔ T) ≤ gens N T := by
  refine le_trans (le_of_tendsto_of_tendsto ((tendsto_gens ..).add (tendsto_gens ..)) (tendsto_gens ..) <|
    eventually_mem_nhdsWithin.mono fun t (p : 0 < t) => ?_) (gens_mono (sup_le x y) (le_refl T))
  have := twist_le X p.le
  have := twist_le Y p.le
  dsimp only
  rw [← add_div, len_sup_eq X Y _, Hom.map_sup]
  exact div_le_div_of_nonneg_right (add_le_add (len_mono_right _ (by order)) (len_mono_right _ (by order))) p.le

def Nearly (r : ℝ) (X Y : K.Mod ι) : Prop := ∃ A, rk A ≤ r ∧ X ≤ Y ⊔ sub A

namespace Nearly

theorem mono (h : Nearly r X Y) (a : N ≤ X) (b : Y ≤ Z) : Nearly r N Z := h.imp fun _ h => ⟨h.1, by grw [a, h.2, b]⟩

theorem trans : Nearly r X Y → Nearly s Y Z → Nearly (r + s) X Z := fun ⟨A, a, h⟩ ⟨B, b, k⟩ =>
  ⟨A ⊔ B, (rk_sup_le ..).trans (add_le_add a b), by grw [h, k, Hom.map_sup]; order⟩

theorem sup {X : J → K.Mod ι} {r : J → ℝ} (h : ∀ j, Nearly (r j) (X j) Y) (s : Finset J) : Nearly (∑ j ∈ s, r j) (s.sup X) Y := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⊥, by simp⟩
  | cons j s _ ih =>
    obtain ⟨⟨A, a, h⟩, B, b, k⟩ := And.intro (h j) ih
    exact ⟨A ⊔ B, by grw [rk_sup_le, a, b, Finset.sum_cons], by grw [Finset.sup_cons, h, k, Hom.map_sup]; order⟩

theorem act (h : Nearly r X Y) (f : K.Map ι κ) : Nearly r (f.act X) (f.act Y) :=
  have ⟨A, a, l⟩ := h; ⟨f.image A, (f.rk_image_le _).trans a, (act_mono _ l).trans (by rw [act_sup, act_sub])⟩

theorem of_gens (h : gens X Y ≤ r) (w : X ≲ ball 0) : Nearly r X Y :=
  have ⟨A, _, l, e⟩ := exists_generators X Y w; ⟨span A, e.trans_le h, l.trans (sup_le_sup_left (le_sub_span _) _)⟩

theorem gens_le (h : Nearly r X Y) (w : X ⊔ Y ≲ ball 0) : gens X Y ≤ r := by
  obtain ⟨A, a, l⟩ := h
  have : X ≤ (X ⊔ Y) ⊓ sub A ⊔ Y := by rw [inf_sup_assoc_of_le _ le_sup_right]; order
  refine (gens_mono this le_rfl ((sup_le inf_le_left le_sup_right).trans_within (w.trans (by within)))).trans ?_
  rw [gens_sup]; exact (gens_le_rk ..).trans ((rk_mono (span_le_iff.2 inf_le_right)).trans a)

theorem nakayama (h : Nearly r X (Y ⊔ twist t X)) (p : 0 < t) (w : X ≲ ball 0) : Nearly r X Y := h.imp fun A h => ⟨h.1, le_of_gens <|
  le_of_tendsto (tendsto_gens ..) <| ((eventually_le_nhds p).filter_mono nhdsWithin_le_nhds).mono fun s l => by
    have : twist t X ≤ twist s X := by gcongr
    rw [len_of_le (h.2.trans (by order)), zero_div]⟩

end Nearly
end

variable [SteinbergRankThree.Datum] {n : ℕ} {Y : Fibre n K} (v : Y.Vertex) {A C D E : Filling.Divisor n} {a c f : Y.Pt → Bop K} {J : Type} [Fintype J]

theorem act_level_within (h : Y.Acts E A a) (r) : (Y.act E A a).act (level v E r) ≲ v.lattice A := by rw [act_twist]; within [v.act_within h]

theorem nearly_into (h : Y.Acts E A a) (l : s < t) : Nearly (rk (Y.frame A) * share v t a) ((Y.act E A a).act (level v E 0)) (level v A s) := by
  have b := act_level_within v h 0
  refine .of_gens (gens_le_share v b l ?_) (b.trans (v.bounded _))
  rw [v.len_eq_jet _ (inf_le_left.trans_within b), add_sub_cancel_right, ← v.len_jets _ _ _ h.1 h.2]
  refine len_mono (le_inf ((act_mono _ inf_le_left).trans ?_) ((act_mono _ inf_le_right).trans ?_)) le_rfl (by within)
  · rw [v.act_jet h]; refine act_mono _ ?_; grw [act_twist, v.jet_le]; simp
  · grw [act_twist, v.jet_le, lat_le_ball]; simp

theorem nearly_onto (h : Y.Acts E A a) (l : s < t) :
    Nearly (rk (Y.frame A) - rk (Y.frame E) * share v s a) (level v A t) ((Y.act E A a).act (level v E 0)) := by
  have b := (act_level_within v h 0).trans (v.bounded _)
  have k := (gens_add_gens (X := (Y.act E A a).act (level v E 0)) (Y := level v A t) le_sup_left le_sup_right ⊥ (by within [b, v.bounded A])).trans
    ((gens_le_rk ..).trans (rk_mono (span_le_iff.2 (sup_le (h.act_le_sub _) (span_le_iff.1 (by simp))))))
  rw [sup_bot_eq, sup_bot_eq] at k
  suffices rk (Y.frame E) * share v s a ≤ gens ((Y.act E A a).act (level v E 0)) (level v A t) from .of_gens (by linarith) (by within [v.bounded A])
  calc _ ≤ gens ((v.onJets E a).act (lat (v.jets E))) (ball t) := by
        refine le_of_mul_le_mul_left (le_trans ?_ (len_sup_twist_le _ _ (sub_pos.2 l).le)) (sub_pos.2 l)
        rw [len_sup_twist_eq_ker _ _ (sub_pos.2 l).le (FilledFibreForms.diag_within _), twist_ball, show -(t - s) + t = s by ring, v.len_jets _ _ _ h.1 h.2, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (Flags.le_length v a l.le) (rk_nonneg _)
    _ ≤ _ := by
        convert gens_act_le (v.jet A E) _ (Z' := ball t) _ using 2
        · rw [v.act_jet h, act_twist, v.onto le_rfl]; simp
        · grw [act_twist, v.jet_le, lat_le_ball]; simp

theorem exists_solution [v.Good] {D : J → Filling.Divisor n} {g : J → Y.Pt → Bop K} (hf : Y.Acts E A f) (hg : ∀ j, Y.Acts (D j) A (g j)) (z : v.height E = 0)
    (l : Nearly r ((Y.act E A f).act (level v E 0)) (Finset.univ.sup fun j => (Y.act (D j) A (g j)).act (level v (D j) t))) (p : 0 < θ) :
    ∃ e ∈ Y.forms E, ∃ u : J → _, Bound v 0 e ∧ (∀ j, u j ∈ Y.forms (D j) ∧ Bound v t (u j)) ∧ f * e =ᶠ[Y.large] ∑ j, g j * u j ∧
      rk (Y.frame E) * (1 - share v θ e) ≤ r := by
  replace l := l.gens_le (((act_level_within v hf 0).sup (Finset.sup_induction (p := (· ≲ _)) (by within) (fun _ a _ b => a.sup b)
    fun j _ => act_level_within v (hg j) t)).trans (v.bounded _))
  rw [gens_act_eq, level, z, add_zero, twist_zero, ← gens_inf] at l
  generalize e : v.lattice E ⊓ _ = Z at l
  obtain ⟨u, i, eq, len⟩ := Levels.exists_row v (J := Option J) (D := (·.elim E D)) (B := E) (A := A) (r := (·.elim 1 0)) (Z := Z)
    (c := (·.elim (-f) fun j => pw (t + v.height (D j)) * g j)) (by rintro (_ | _); exacts [.one le_rfl, .zero])
    (by rintro (_ | j); exacts [hf.neg, (hg j).acts_power_mul _]) (e ▸ inf_le_left) fun x m => by
      subst e
      obtain ⟨y, my, s⟩ := FilledFibreForms.exists_sum_eq (Lin.Map.mem_preimage.1 m.2)
      have k (j) : y j ∈ (Y.act (D j) A (pw (t + v.height (D j)) * g j)).act (v.lattice (D j)) := by simpa [(hg j).act_power_mul, act_comp, act_twist] using my j
      choose w mw e using fun j => Lin.Map.mem_image.1 (k j)
      refine ⟨(Option.casesOn · x w), by rintro (_ | j); exacts [m.1, mw j], ?_, ?_⟩ <;> rw [Fintype.sum_option]
      · change Y.app E A (-f) x + ∑ j, Y.app (D j) A _ (w j) = 0
        simp only [Option.elim_some, e, s]; simp [Frames.app, hf.act_neg]
      · change Y.app E E 1 x + ∑ j, Y.app (D j) E 0 (w j) = x
        rw [Y.app_self (v.lattice_le_sub _ m.1)]; simp [Frames.app]
  refine ⟨u none, (i none).mem, fun j => pw (t + v.height (D j)) * u j, by simpa [z] using (bound_iff (i none).mem).1 (i none).vanishes,
    fun j => ⟨Y.mul_mem' (Y.const_mem _) (i j).mem (zero_add _), ((bound_iff (i j).mem).1 (i j).vanishes).bound_power_mul _ (by simp)⟩, eq.mono fun y e => ?_, le_of_mul_le_mul_left ?_ p⟩
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, power_comm₂ _ (g _), mul_assoc] at e
    exact neg_add_eq_zero.1 e
  have a := (len_triangle (v.lattice E) (Z ⊔ twist θ (v.lattice E)) (twist θ (v.lattice E)) (by subst e; within))
  have b := mul_le_mul_of_nonneg_left (Flags.length_le v (u none) p.le) (rk_nonneg (Y.frame E))
  specialize len θ
  rw [len_twist_self _ p.le (v.bounded E), v.span_lattice] at a
  simp [Frames.List.depth, z] at len a b
  nlinarith [len_sup_twist_le (v.lattice E) Z p.le]

theorem nearly_inside {g} (hc : Y.Acts E D c) (hg : Y.Acts E A g) (le : D ≤ A) (p : 0 < θ) :
    Nearly (rk (Y.frame D) - rk (Y.frame E) * share Y.gauss θ c + rk (Y.frame A) * share Y.gauss (4 * θ) (c - g)) (twist (2 * θ) (inside Y A D))
      ((Y.act E A g).act (level Y.gauss E 0) ⊔ twist θ (level Y.gauss A (2 * θ))) := by
  have one := Frames.Acts.one (Y := Y.toFrames) le
  have hc' : Y.Acts E A c := by simpa using one.mul hc
  obtain ⟨X, r, l⟩ := nearly_into Y.gauss (hc'.sub hg) (s := θ + 2 * θ) (t := 4 * θ) (by linarith)
  refine (((nearly_onto Y.gauss hc (s := θ) (t := 2 * θ) (by linarith)).act (Y.act _ A 1)).mono (by simp [inside, act_twist]) le_rfl).trans ⟨X, r, ?_⟩
  rw [← act_comp, ← one.act_mul hc, one_mul, ← add_sub_cancel g c, hg.act_add (hc'.sub hg), twist_level, sup_assoc]
  exact (act_add_le ..).trans (sup_le_sup_left l _)

theorem IsNet.level_le {Θ 𝓜} (net : IsNet Y s Θ 𝓜) (le : both s + Θ ≤ deg A) (t) : level Y.gauss A t ≤ Finset.univ.sup fun m : 𝓜 => twist t (inside Y A (A - m.1)) := by
  have k {X : K.Mod (Fin (Y.dim A))} (f) (h : X ≤ 𝓜.sup f) : twist t X ≤ Finset.univ.sup fun m : 𝓜 => twist t (f m.1) :=
    twist_le_iff.2 (h.trans (Finset.sup_le fun m a => twist_le_iff.1 (Finset.le_sup (f := fun m : 𝓜 => twist t (f m.1)) (Finset.mem_univ ⟨m, a⟩))))
  have e : inside Y A A = level Y.gauss A 0 := Y.act_self (span_le_iff.1 (by simp))
  simpa only [e, twist_level, add_zero] using k _ (net.le le_rfl le)

theorem IsNet.exists_solution {Θ 𝓜} (net : IsNet Y s Θ 𝓜) {g : 𝓜 → Y.Pt → Bop K} (le : both s + Θ ≤ deg (C + (D + E))) (z : Y.gauss.height E = 0) (p : 0 < θ)
    (mc : c ∈ Y.forms C) (mf : f ∈ Y.forms (D + C)) (mg : ∀ m, g m ∈ Y.forms (m.1 + C)) :
    ∃ e ∈ Y.forms E, ∃ u : 𝓜 → _, Bound Y.gauss 0 e ∧ (∀ m : 𝓜, u m ∈ Y.forms (D + E - m) ∧ Bound Y.gauss (-(4 * θ)) (u m)) ∧ f * e =ᶠ[Y.large] ∑ m, g m * u m ∧
      rk (Y.frame E) * (1 - share Y.gauss θ e) ≤ rk (Y.frame (C + (D + E))) * share Y.gauss (-θ) f + ∑ m : 𝓜, (rk (Y.frame (C + (D + E) - m)) -
        rk (Y.frame (D + E - m)) * share Y.gauss θ c + rk (Y.frame (C + (D + E))) * share Y.gauss (4 * θ) (c - g m)) := by
  wlog o : ∀ j : Option (Option 𝓜), Off Y.sites (j.elim c (·.elim f g))
  · obtain ⟨π, o⟩ := Y.exists_off_family Y.countable (b := fun j : Option (Option 𝓜) => j.elim c (·.elim f g)) (by rintro (_ | _ | m); exacts [⟨_, mc⟩, ⟨_, mf⟩, ⟨_, mg m⟩])
    obtain ⟨e, me, u, be, mu, eq, r⟩ := this net le z p (Y.perm_mem π mc) (Y.perm_mem π mf) (fun m => Y.perm_mem π (mg m))
      (by rintro (_ | _ | m); exacts [o none, o (some none), o m])
    exact ⟨π⁻¹ • e, Y.perm_mem _ me, fun m => π⁻¹ • u m, be.mono fun _ h => h.perm _, fun m => ⟨Y.perm_mem _ (mu m).1, (mu m).2.mono fun _ h => h.perm _⟩,
      eq.mono fun y e => by simpa [Finset.smul_sum] using congr(π⁻¹ • $e), by simpa only [share, ← smul_sub, Pi.smul_apply, Bop.count_perm] using r⟩
  generalize eA : C + (D + E) = A at *
  have hf : Y.Acts E A f := .of_mem mf (o (some none)) (by rw [← eA]; abel)
  have hg (m : 𝓜) : Y.Acts (D + E - m) A (g m) := .of_mem (mg m) (o m) (by rw [← eA]; abel)
  refine Monomials.exists_solution Y.gauss hf hg z ((nearly_into Y.gauss hf (s := -(2 * θ)) (by linarith)).trans ?_) p
  let M := Finset.univ.sup fun m : 𝓜 => (Y.act (D + E - m) A (g m)).act (level Y.gauss _ 0)
  suffices h : Nearly _ (level Y.gauss A (2 * θ)) M by
    refine (h.act (scalarMap (-(4 * θ)))).mono (by simp only [act_scalarMap, twist_level]; ring_nf; rfl) (act_le_iff.2 (Finset.sup_le fun m a => act_le_iff.1 ?_))
    exact Finset.le_sup_of_le a (by simp [act_twist, add_comm])
  refine .nakayama ((Nearly.sup (fun m => ?_) .univ).mono (net.level_le le _) le_rfl) p (by within [Y.gauss.bounded A])
  exact (nearly_inside (.of_mem mc (o none) (by rw [← eA]; abel)) (hg m) (sub_le_self A (net.nonneg m m.2)) p).mono le_rfl
    (sup_le_sup_right (Finset.le_sup (f := fun m : 𝓜 => (Y.act (D + E - m) A (g m)).act (level Y.gauss _ 0)) (Finset.mem_univ m)) _)

end SteinbergForms.Cover.Monomials
