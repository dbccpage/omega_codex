import Gln.GaussianModel.RankTwo.Points.Separation.CommonKernels
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.RankTwo.GenericSurface.UltrapowerEmbedding

noncomputable section
namespace RankTwoForms.Points.Separate
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset ValuedField Stable

theorem exists_relations {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {k : SubField K} (rich : k.Rich)
    (flat : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : K.Sub ι⦄, k X → k Y → rk (X ⊔ Y) ≤ rk (red X ⊔ red Y)) {X R : K.Sub ι} (x : old k X) (y : old k R) {d Θ : ℝ}
    (p : 0 < d) (l : 2 * d ≤ Θ) : ∃ G, k G ∧ excMod d (X ⊓ (R ⊔ G)) R = 0 ∧ (Θ - 2 * d) * exc X (R ⊔ G) ≤ Θ * excMod Θ X R := by
  let σ : PartialFieldEmb k K.Res := (red.toPPoint k).toPartialFieldEmb flat
  let M := lat X ⊔ lat R
  let T : K.Sub ((ι ⊕ ι) ⊕ ι) := (X.prod R).comap .fst ⊓ (scalarRel (-d)).comap (.pair ((.fst + .snd : Mat _ ι).comp .fst) .snd)
  have eq : lead d M = (red T).map .snd := by
    have m : M = (lat (X.prod R)).map (.fst + .snd) := by simp [M, Lin.Sub.sup_eq_map]
    rw [← fib_lat_map, lead, ← fib_inf_ball, twist_eq_relImage, m]; congr 1; ext x
    simp only [T, lat, Hom.map_inf, Hom.map_comap, mem_map_snd]
    generalize sub (X.prod R) = P, (.fst + .snd : Mat (ι ⊕ ι) ι) = f, sub (scalarRel (-d) : K.Sub (ι ⊕ ι)) = G
    rw [← ball_prod (ι := ι ⊕ ι)]; simp [Lin.Sub.Rel, -ball_prod]; grind
  have t : old k T :=
    have : old k (scalarRel (-d) : K.Sub (ι ⊕ ι)) := Nullstellensatz.Constants.baseConstantPart_iff.2 fun _ _ => Nullstellensatz.Constants.follows_of_on (on_scalarRel _ _)
    by unfold T; in_class
  replace t : old σ.range (red T) := rich.value_mem_overfield (y := red.toPPoint ⊤) (σ := σ) ⟨le_top, fun _ => rfl⟩ (fun _ _ _ => σ.range_self) trivial t
  obtain ⟨_, ⟨G, n, rfl⟩, (h : IsCompl _ (red G))⟩ := (rich.range σ).exists_isCompl (Class.map _ (f := .snd) t)
  rw [← eq] at h
  have r : red R ≤ lead d M := (lead_lat _ p.le).ge.trans (lead_mono le_rfl le_sup_right)
  have s := red_sup_of_disjoint' (h.disjoint.mono_left r)
  have z : lat G ⊓ M ≤ ⊥ ⊔ ball d := le_sup_ball_of_lead bot_le fun u l => by grw [lead_inf_le, l, lead_lat _ p.le, h.symm.inf_eq_bot]; simp
  refine ⟨G, n, (excMod_eq_zero p).2 ?_, ?_⟩
  · calc _ ≤ (lat R ⊔ lat G) ⊓ M := by rw [← lat_sup s]; exact le_inf (by gcongr; simp) (le_sup_of_le_left (by gcongr; simp))
      _ ≤ _ := by rw [sup_inf_assoc_of_le _ le_sup_right]; exact sup_le_sup inf_le_left (by simpa using z)
  have a := mul_excess_lead_le M (sub R ⊔ ball Θ) (s := d) (t := Θ - d) (by linarith) (by dsimp only [M]; within)
  rw [lead_sup_ball _ (by linarith), lead_sub, excess_of_ge₂ r, len_sup_of_le (le_sup_of_le_left inf_le_left), ← mul_excMod _ _ (by linarith)] at a
  have b := congrArg rk s; have c := rk_sup_add_inf (red R) (red G); have f := rk_sup_add_inf (lead d M) (red G)
  simp only [h.sup_eq_top, h.inf_eq_bot, (h.disjoint.mono_left r).eq_bot, Spec.rk_eq, rk_top, rk_bot] at a b c f
  exact a.trans' (mul_le_mul (by linarith) (by unfold exc; linarith [rk_le_card (X ⊔ (R ⊔ G))]) (exc_nonneg ..) (by linarith))

theorem exc_map_top_eq {K : Lin} [Ranked K] {ι : Type} [Finite ι] (M : Mat Unit ι) (B : K.Sub ι) : exc (.map M ⊤) B = 1 - rk (B.comap M) := by
  have a := rk_exact M (⊤ : K.Sub _); have b := rk_exact M (B.comap M)
  rw [Lin.Sub.map_comap_eq, inf_eq_right (b := ker M) |>.2 fun _ m => by simp_all] at b
  simp at a; rw [excess_eq_rank_sub_rank_inf₂]; linarith

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} {R : S.Realises Y} {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K} (emb : F.Embeds R f) {k n : ℕ}
include emb

theorem exists_lift {α : Type} [Fintype α] [Nonempty α] (A : α → S.const.lin.Sub Unit) {δ θ : ℝ} (p : 0 < δ) (l : δ ≤ 1 / 2) (o : 0 < θ) :
    ∃ J, (redMod (δ * θ) (f J) ≤ univ.inf fun j => redMod (δ * θ) (f (A j))) ∧ rk (univ.inf fun j => redMod θ (f (A j))) ≤ rk J + 2 * δ := by
  let e := f.compPartialFieldEmb S.const.toLin
  have rich : R.base.Rich := ⟨R.packings, R.swaps.mono le_rfl le_top⟩
  have ol {ι : Type} [Finite ι] (X : S.const.lin.Sub ι) : old (e.restrict R.base_le).range (f X) := by
    simpa [e] using rich.compatible_with_map e R.base_le (fun _ _ _ => (e.restrict R.base_le).range_self) (S.const.incl_mem X) (le_baseConstants_of_swaps R.swaps trivial)
  let M : Mat Unit (Σ _ : α, Unit) := .pull Sigma.snd
  have comap {K : Lin} (A : α → K.Sub Unit) : (Lin.Sub.sigma A).comap M = univ.inf A := by ext; simp [M]
  have range (t) : redMod t (f (.map M ⊤)) = .map M ⊤ := by
    have r {K : Lin} [Ranked K] : rk ((⊤ : K.Sub _).map M) = rk (⊤ : K.Sub Unit) :=
      rk_map_eq fun x _ e => funext fun u => by simpa [M] using congrFun e ⟨Classical.arbitrary _, u⟩
    exact (eq_of_le_of_rk_le (by simpa using (redMod t).map_le (f := M) (⊤ : F.K.Sub _)) (by simp [r])).symm
  obtain ⟨_, ⟨G, -, rfl⟩, a, b⟩ := exists_relations (rich.range (e.restrict R.base_le)) (by
    rintro ι _ _ _ ⟨X, x, rfl⟩ ⟨Z, z, rfl⟩
    change rk (f (S.const.toLin X) ⊔ f (S.const.toLin Z)) ≤ rk (red (f (S.const.toLin X)) ⊔ red (f (S.const.toLin Z)))
    have := F.limit.excess_red_lim_eq_excess_ulim (P := fun _ => Neutral) (X := fun _ => R.emb X) (Y := fun _ => R.emb Z) (.of_forall fun _ _ p _ _ _ _ _ _ n => testAt_neutral _ _ _ _ n)
      (.of_forall fun _ => R.neutral x) (.of_forall fun _ => R.neutral z)
    rw [emb.base x, emb.base z]; simpa only [exc, ValuedLimit.lim, Spec.rk_eq, sub_le_sub_iff_right] using! (F.limit.point.excess_spec_le ..).trans this.ge)
    (ol (.map M ⊤)) (ol (.sigma A)) (mul_pos p o) (Θ := θ) (by nlinarith)
  rw [show e.restrict R.base_le G = f (S.const.toLin G) from rfl, ← f.map_sup, excMod_eq_excess] at a b
  generalize Lin.Sub.sigma A ⊔ S.const.toLin G = B at a b
  refine ⟨B.comap M, ?_, ?_⟩
  · grw [← comap, ← Lin.Sub.map_le_iff, (redMod _).map_le, ← f.map_map, Lin.Sub.map_comap_eq, f.map_inf, excess_eq_zero₂.1 a]; simp
  · rw [range, Emb.excess_hom_eq, exc_map_top_eq, exc_map_top_eq, f.map_sigma, Lax.map_sigma, comap] at b
    exact le_of_mul_le_mul_left (by nlinarith [mul_nonneg (mul_pos p o).le (rk_nonneg (B.comap M))]) o

theorem exists_depth {s} (h : FixedOn Y.toRules s) (mem : F ∈ s) (k0 : 0 < k) (n0 : 0 < n) {u : Fin k → Member} {U ε} {V : Fin n → _} (mU : MeasurableSet U)
    (mV : ∀ j, MeasurableSet (V j)) (l : score S Y F u red U V < ε) : ∃ J, ∃ θ > 0, error S Y F u (redMod θ) U (redMod θ (f J)) < ε := by
  have : Nonempty (Fin n) := ⟨0, n0⟩
  have snoc {n} {p : Set Lattices.Lat → Prop} {V : Fin n → _} {U} : (∀ j, p (Fin.snoc (α := fun _ => _) V U j)) ↔ (∀ j, p (V j)) ∧ p U := by simp [Fin.forall_fin_succ']
  obtain ⟨δ, p, half, l⟩ := ((eventually_le_nhds one_half_pos).and ((by fun_prop : Continuous fun δ : ℝ =>
    score S Y F u red U V + 2 ^ k * ((4 * n + 6) * δ)).continuousAt (x := 0).eventually_lt_const (u := ε) (by simpa))).exists_gt
  have t {U} (m : MeasurableSet U) := tendsto_room R F u (snoc.2 ⟨mV, m⟩) p
  obtain ⟨N, l⟩ := ((((((t mU).sub (t mU.compl)).add ((tendsto_room R F u mV p).sub (tendsto_room R F u mV one_pos))).const_mul (2 ^ k)).const_add (MeasureTheory.volume.real U)).add_const
    (2 ^ k * ((4 * n + 6) * δ)) |>.eventually_lt_const (u := ε) (by rw [sub_self, add_zero]; exact l)).exists
  have o : (0 : ℝ) < 1 / (N + 1) := Nat.one_div_pos_of_nat
  rw [one_mul] at l; generalize (1 / (N + 1) : ℝ) = θ at o l
  obtain ⟨ν, _, _, h⟩ := exists_fixed R u (snoc.2 ⟨snoc.2 ⟨mV, mU⟩, mU.compl⟩) h k0 (mul_pos p o) o p
  have le : δ * θ ≤ θ := by nlinarith
  let v : Weight F.Pt := ν.map fun g _ => (g, 0)
  let P (t V) := Matches (kernel S Y F u (redMod t)) F.w v (F.plane ⁻¹' V) δ
  have a : ∀ j, P _ _ := h F mem _ ⟨le_rfl, le⟩; have b : ∀ j, P _ _ := h F mem _ ⟨le, le_rfl⟩
  rw [snoc, snoc] at a b
  have near {t n} {V : Fin n → _} (h : ∀ j, P t (V j)) : |room S Y F u V (redMod t) - room S Y F u V (redMod t) v| ≤ n * δ := by
    simpa only [top_inf_eq] using! abs_meet_sub_le h ⊤
  let C (t) := meet (kernel S Y F u (redMod t)) (F.plane ⁻¹' V ·)
  have bdd : Bdd fun z => error S Y F u (redMod (δ * θ)) U (C _ z) := Weight.bdd_apply _ (by fun_prop)
  have mean : (v.pow n fun z => error S Y F u (redMod (δ * θ)) U (C _ z)) ≤ score S Y F u (redMod (δ * θ)) U V v + 2 ^ k * (2 * δ) := by
    have ind (U : Set Lattices.Lat) (z : F.Pt) : (F.plane ⁻¹' U).indicator (1 : F.Pt → ℝ) z = U.indicator 1 (F.plane z) := rfl
    have this {U} (h : P (δ * θ) U) := (v.pow n).abs_sub_le_const fun z => h (C _ z)
    have x := neg_le_of_abs_le (this a.1.2); have y := le_of_abs_le (this a.2)
    simp only [ind, C, room_sub] at x y
    simp only [error_eq R u _ mU, Weight.map_add, Weight.const_mul, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, one_mul, score, add_assoc, ← mul_add]
    gcongr _ + _ * ?_; linarith
  obtain ⟨g, l⟩ := Frequently.exists <| (ν.pow n).frequently_lt_const (c := ε - 2 ^ k * (2 * δ)) <| (pow_map ν (fun g _ => (g, 0)) fun z =>
    error S Y F u (redMod (δ * θ)) U (C _ z) + 2 ^ k * (rk (C (δ * θ) z) - rk (C θ z))).symm.trans_lt (by
      have x := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (neg_le_of_abs_le (near (snoc.2 a.1))) (le_of_abs_le (near (snoc.2 ⟨a.1.1, a.2⟩))))
        (add_le_add (neg_le_of_abs_le (near a.1.1)) (le_of_abs_le (near b.1.1)))) (show (0 : ℝ) ≤ 2 ^ k by positivity)
      rw [Weight.map_add, Weight.const_mul, Weight.map_sub]; simp only [score, room, Nat.cast_succ, v, C] at x l mean ⊢; linarith)
  classical
  obtain ⟨J, x, y⟩ := exists_lift emb (fun j => if F.plane (fun _ => (g j, 0)) ∈ V j then prodKer S u fun m => S.const.toLin (S.value (g j) m) else ⊤) p half o
  have e (t) : (univ.inf fun j => redMod t (f (if F.plane (fun _ => (g j, 0)) ∈ V j then prodKer S u fun m => S.const.toLin (S.value (g j) m) else ⊤))) =
      C t fun j _ => (g j, 0) := inf_congr rfl fun j _ => by
    simp only [Set.mem_preimage]; split
    · simp only [map_prodKer, emb.value, kernel, Far.value, far_zero]
    · simp
  rw [e] at x y
  refine ⟨J, _, mul_pos p o, lt_of_le_of_lt ?_ (lt_sub_iff_add_lt.1 l)⟩
  generalize C (δ * θ) (fun j _ => (g j, 0)) = D at x ⊢
  refine (F.w.mono (g := fun z => 2 ^ k * (rk D - rk J) + |2 ^ k * exc D (kernel S Y F u (redMod (δ * θ)) z) - U.indicator 1 (F.plane z)|) fun z => ?_).trans ?_
  · refine (abs_sub_le ..).trans (add_le_add_left ?_ _)
    grw [← mul_sub, abs_mul, abs_of_pos (by positivity), abs_of_nonpos (sub_nonpos.2 (excess_mono₃ x le_rfl)), excess_triangle₄ D (redMod _ (f J)), excess_of_ge₂ x]; simp
  · rw [Weight.map_add, add_comm, add_assoc, ← mul_add, Weight.const, Weight.IsMean.mass_eq, one_mul, error]; gcongr _ + _ * ?_; linarith

end RankTwoForms.Points.Separate
