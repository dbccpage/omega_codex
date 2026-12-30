import Gln.GaussianModel.RankTwo.GenericSurface.Degree.RankModuloDivisor
import Gln.GaussianModel.MaassForms.Variety.Degree.TiltedHeight

namespace RankTwoForms.Degree
open GaussianFoundations Maass Planes Polynomial Filter Finset
open Real (log)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι κ : Type} [Finite ι] {F : Frame W (.N τ)} {v v' n Λ ε : ℝ} {Z : Finset ℤ}

theorem le_tiltHt_right [Fintype κ] (l : 0 ≤ Λ) (A : L.Sub ι) : Fintype.card κ * tiltHt Λ A ≤ tiltHt Λ (A.right κ) := by
  classical
  suffices ∀ s : Finset κ, tiltHt Λ (A.right κ ⊓ s.inf fun k => .ker (.pull (k, ·))) + #s * tiltHt Λ A ≤ tiltHt Λ (A.right κ) from
    le_of_add_le_of_nonneg_right (this univ) (tiltHt_nonneg l _)
  refine Finset.induction (by simp) fun k s n h => ?_
  rw [inf_insert, inf_left_comm, inf_comm, card_insert_of_notMem n]
  set Y := A.right κ ⊓ s.inf fun k => .ker (.pull (k, ·))
  have e : (Y ⊔ .ker (.pull (k, ·))).map (.pull (k, ·)) = A :=
    le_antisymm (Lin.Sub.map_le_iff.2 (sup_le (fun x h => by simp_all [Y]) fun x h => by simp_all)) fun x m =>
      ⟨fun p => if p.1 = k then x p.2 else 0, le_sup_left (a := Y) (by
        simp only [Y, Lin.Sub.mem_inf, Lin.Sub.mem_right, Lin.Sub.mem_finsetInf]
        exact ⟨fun j => by split_ifs <;> simp [m], fun j i => by simp [ne_of_mem_of_not_mem i n]⟩), by simp⟩
  have : tiltHt Λ A ≤ tiltHt Λ (Y ⊔ .ker (.pull (k, ·))) := le_tiltHt fun B b => by
    grw [← ht_map_le (.pull (k, ·)) b, ← dist_map_le (.pull (k, ·)), e]; exact tiltHt_le l (Bdl.map b) _
  push_cast; linarith [tiltHt_pieces l (C := .ker (.pull (k, ·))) (by in_class) Y]

theorem Clear.le_tiltHt {A : L.Sub ι} (a : Clear F A) (p : 0 ≤ n) (l : 0 ≤ Λ) : n * tiltHt Λ A ≤ tiltHt Λ ((admissibleAction F).polys n A) := by
  let π := F.op (space n) (space n) fun _ => 1
  obtain ⟨B, b, o, e⟩ := exists_tiltHt' l A
  have i {A : L.Sub ι} : On F.sitesᶜ A → Indep π.ker A := On.indep_compl ((F.on_op _ _ .one).preimage (Class.bot _))
  have z : Neutral π.ker := (F.neutral_op _ _ .one).preimage (Class.bot _)
  have r : rk π.ker = Fintype.card (Blocks n) - n := by
    have := π.rk_ker_add_range
    rw [show π.range = (admissibleAction F).acts.sub (space n) from Lin.Sub.ext fun x => Lin.Map.mem_image.trans
      ⟨fun ⟨_, _, e⟩ => e ▸ F.op_mem _ _ .one _, fun h => ⟨x, trivial, (F.mem_sub _).1 h⟩⟩, rk_space F p, Nat.card_eq_fintype_card] at this
    linarith
  have top : (admissibleAction F).acts.sub (space n) ⊔ π.ker = ⊤ := eq_top_iff.2 fun x _ =>
    Lin.Sub.mem_sup.2 ⟨π x, F.op_mem _ _ .one _, x - π x, by simp [π, F.op_op _ _ _ .one .one], by simp⟩
  have h := tiltHt_sup_le l (((admissibleAction F).acts.sub (space n)).tens A) (π.ker.tens A)
  rw [← sup_tens a.indep (i a.on), top, show Lin.Sub.tens ⊤ A = A.right (Blocks n) by ext; simp] at h
  grw [← le_tiltHt_right l, tiltHt_le l (Bdl.tens z.1 b) (π.ker.tens A), ht_tens z.1 b (i (o _ a.on)), dist_tens_right (i (o _ a.on)) (i a.on), z.2, r] at h
  unfold Act.polys; rw [← e] at h ⊢; linarith

variable {A : ℤ → L.Sub ι} (c : ∀ z, Clear F (A z))
include c

theorem rk_kern_le {ζ : ℤ} (o : ζ ∉ Z) (l : v' ≤ v + n) :
    rk ((admissibleAction F).kern v' n Z A) ≤ rk ((admissibleAction F).kern v n Z A) + rk (((admissibleAction F).jet v' n ζ).image ((admissibleAction F).kern v' n Z A)) := by
  have s := Tame.id.mul (.pow (X - C ζ) (short_dim (τ := τ) n))
  have d := (Tame.taylor (-ζ)).comp ((Tame.part one_ne_zero (dim (τ := τ) n)).comp (.taylor ζ))
  grw [← ((admissibleAction F).jet v' n ζ).rk_exact ((admissibleAction F).kern v' n Z A), ← ((admissibleAction F).op v v' fun i f => (X - C ζ) ^ dim n i * f).rk_image_le ((admissibleAction F).kern v n Z A)]
  gcongr; intro y h
  obtain ⟨⟨m, h⟩, z⟩ := by simpa only [Lin.Sub.mem_inf, Act.mem_kern, Lin.Map.mem_preimage, Lin.Sub.mem_bot] using h
  have key {m T} (t : Tame T) : (admissibleAction F).op v m (fun i f => T i ((X - C ζ) ^ dim n i * f))
      ((admissibleAction F).op v' v (fun i f => taylor (-ζ) (part 1 (dim n i) (taylor ζ f))) y) = (admissibleAction F).op v' m T y := by
    have a := (t.comp s).comp ((Tame.cut (dim v)).comp d)
    have b := (t.comp (.taylor (-ζ))).comp ((Tame.cut (dim n)).comp (.taylor ζ))
    rw [← (admissibleAction F).op_congr (a.add b) t, Act.op_add _ a b, ← Act.op_op _ (t.comp s) d, ← Act.op_op _ (t.comp (.taylor (-ζ))) (.taylor ζ), z, map_zero, add_zero]
    refine fun i k lt => ⟨0, ?_⟩
    rw [mul_zero, sub_eq_zero, ← t.1, cut_of_degree]
    · refine congrArg _ (taylor_injective ζ ?_)
      generalize (X ^ k : ℤ[X]) = f
      ext j; simp +contextual [taylor_taylor, coeff_X_pow_mul', coeff_part, -eq_intCast]; grind
    · rw [degree_taylor, degree_lt_iff_coeff_zero]
      exact fun j h => (coeff_part one_ne_zero).trans (coeff_eq_zero_of_natDegree_lt (by
        grw [dim_mono l, dim_add] at lt; rw [natDegree_taylor, natDegree_X_pow]; omega))
  refine Lin.Map.mem_image.2 ⟨_, Act.mem_kern.2 ⟨Act.op_top _ d, fun z i => ?_⟩, (key .id).trans (Act.op_id _ m)⟩
  refine (c z).cancel (g := taylor z (X - C ζ)) (by simpa [sub_eq_zero, -eq_intCast] using ne_of_mem_of_not_mem i o) (short_dim n) (.taylor z) ?_
  simpa only [← taylor_pow, ← taylor_mul, key (.taylor z)] using h z i

theorem ht_jets (p : 0 ≤ n) (a : ℕ) : ∃ C, ∀ ζ : ℕ, 0 < ζ → (ζ : ℤ) ∉ Z → letI I := ((admissibleAction F).jet (a * n) n ζ).image ((admissibleAction F).kern (a * n) n Z A)
    ht I ≤ C + n * log ζ * ((a + 1) * rk I - rk ((admissibleAction F).kern (a * n) n Z A)) := by
  induction a with
  | zero =>
    have : (admissibleAction F).polys ((0 : ℕ) * n) (⊤ : L.Sub ι) = ⊥ := rk_eq_zero.1 (by simp [Act.rk_polys_top])
    exact ⟨0, by simp [Act.kern, this]⟩
  | succ a H =>
    obtain ⟨C, H⟩ := H
    refine ⟨C + ht ((admissibleAction F).kern ((a + 1 : ℕ) * n) n Z A) + (a + 1) * n * log 2 * Nat.card (Blocks n × ι), fun ζ o i => ?_⟩
    have l : a * n ≤ (a + 1 : ℕ) * n := by gcongr; simp
    have le : ((admissibleAction F).jet _ n ζ).image ((admissibleAction F).kern (a * n) n Z A) ≤ ((admissibleAction F).jet _ n ζ).image ((admissibleAction F).kern ((a + 1 : ℕ) * n) n Z A) :=
      Lin.Map.image_le_iff.2 fun y h => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, Act.mem_kern.2 ⟨Act.op_top _ .id, fun z i => by
        rw [Act.op_incl _ (.taylor z) l]; exact (Act.mem_kern.1 h).2 z i⟩, Act.op_incl _ (.taylor ζ) l⟩)
    have m := mor_jet (ι := ι) F (v := (a + 1 : ℕ) * n) (n := n) (z := ζ) (b := 2 * ζ) (by positivity) (by omega)
    have b := (hasMap_op_of_tame F (n := n) (.taylor ζ)).image (bdl_ints_kern (v := a * n) (n := n) (Z := Z) c)
    have h := m.fibre (bdl_ints_kern (n := n) (Z := Z) c) b
    simp only [sup_eq_left.2 le, deg_zero, deg_const, map_smul, AllFields.degree_infty, smul_eq_mul] at h
    grw [← ht_nonneg (Bdl.inf (bdl_ints_kern c) (m.bundle_preimage₂ b)), Nat.cast_mul, Real.log_mul (by simp) (by positivity)] at h
    have x := mul_le_mul_of_nonneg_left (rk_kern_le c (v := a * n) (v' := (a + 1 : ℕ) * n) (n := n) i (by simp [add_mul])) (by positivity : 0 ≤ n * log ζ)
    specialize H ζ o i
    generalize ((admissibleAction F).jet _ n ζ).image ((admissibleAction F).kern (a * n) n Z A) = I at *
    generalize ((admissibleAction F).jet _ n ζ).image ((admissibleAction F).kern ((a + 1 : ℕ) * n) n Z A) = J at *
    have y := mul_le_mul_of_nonneg_left ((sub_le_self _ (rk_nonneg I)).trans (rk_le_card J)) (by positivity : 0 ≤ (a + 1) * n * log 2)
    push_cast at h ⊢; linarith

theorem exists_directions {P : ℤ → Prop} (H : ∀ᶠ ζ : ℕ in atTop, P ζ) {a k : ℕ} (o : 0 < n) (k0 : 0 < k) (l : k ≤ a) (e : a * n = v)
    (small : 5 * v * Nat.card ι / k < ε) : ∃ Z : Finset ℤ, #Z * n ≤ k * v ∧ (∀ z ∈ Z, P z) ∧
    ∀ᶠ ζ : ℕ in atTop, tiltHt (v * log ζ) (A ζ) / log ζ + v * (Nat.card ι - rk (A ζ)) ≤ (admissibleAction F).rank v n Z A + ε := by
  subst e
  obtain ⟨η, p, e⟩ : ∃ η ≥ 0, n * Nat.card ι = k * η := ⟨n * Nat.card ι / k, by positivity, by field⟩
  obtain ⟨Z, card, good, max⟩ : ∃ Z, #Z ≤ a * k ∧ (∀ z ∈ Z, P z) ∧ ∀ z, P z → (admissibleAction F).rank (a * n) n (insert z Z) A ≤ (admissibleAction F).rank (a * n) n Z A + η := by
    by_contra! more
    have key : ∀ j ≤ a * k, ∃ Z, #Z ≤ j ∧ (∀ z ∈ Z, P z) ∧ j * η ≤ (admissibleAction F).rank (a * n) n Z A := Nat.rec (by simp) fun j h l =>
      let ⟨Z, c, g, r⟩ := h (by omega)
      let ⟨z, g', r'⟩ := more Z (by omega) g
      ⟨insert z Z, (card_insert_le ..).trans (by omega), by simpa [g'], by push_cast; linarith⟩
    obtain ⟨Z, c, g, r⟩ := key _ le_rfl
    obtain ⟨z, -, r'⟩ := more Z c g
    grw [← r, Act.rank_eq _ (by positivity), ← rk_nonneg] at r'
    push_cast at r'; linarith [congr(a * $e)]
  obtain ⟨C, height⟩ := ht_jets (Z := Z) c o.le a
  refine ⟨Z, by grw [card]; push_cast; linarith, good, ?_⟩
  replace small : 0 < ε - 5 * a * η := by rw [div_lt_iff₀ (by positivity)] at small; exact pos_of_mul_pos_left (b := (k : ℝ)) (by linear_combination small - 5 * a * e) (by simp)
  filter_upwards [H, eventually_gt_atTop 1, Z.eventually_all.2 fun z _ => eventually_gt_atTop z.natAbs,
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (mul_pos o small)).eventually_ge_atTop C] with ζ g one new big
  have pos : 0 < log ζ := Real.log_pos (mod_cast one)
  specialize max ζ g
  rw [Act.rank_insert, add_le_add_iff_left] at max
  have h := ((c ζ).le_tiltHt (Λ := (a + 1) * n * log ζ) o.le (by positivity)).trans
    (tiltHt_le (by positivity) ((hasMap_op_of_tame F (.taylor ζ)).image (bdl_ints_kern (v := a * n) (n := n) (Z := Z) c)) _)
  grw [height ζ (by omega) fun i => by simpa using new _ i, dist_eq_two_mul_excess, max, (c ζ).rk_polys o.le,
    ← tiltHt_mono (Λ := a * n * log ζ) (Λ' := (a + 1) * n * log ζ) (by positivity) (by gcongr; simp), big] at h
  have : n * rk (A ζ) + 2 * η ≤ 3 * a * η := by
    grw [rk_le_card, e, l]; linarith [le_mul_of_one_le_left p (Nat.one_le_cast.2 (k0.trans_le l))]
  rw [← le_sub_iff_add_le, div_le_iff₀ pos, Act.rank_eq _ (by positivity)]
  exact le_of_mul_le_mul_left (by dsimp only [Function.comp] at h; linear_combination h + n * log ζ * this) o

end RankTwoForms.Degree
