import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.KoszulHomology

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory RamanujanBound RamanujanBound.Axes Finset Function Grand Submodule
open scoped ENNReal

section
variable {R : Type} [Ring R] (ℓ : QuaternionForms.Gauge R) {U₀ U₁ U₂ U₃ W₁ W₂ W₃ : Type} [AddCommGroup U₀] [Module R U₀] [AddCommGroup U₁] [Module R U₁] [AddCommGroup U₂] [Module R U₂]
  [AddCommGroup U₃] [Module R U₃] [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] [AddCommGroup W₃] [Module R W₃]

theorem zigzag {d₁ : U₁ →ₗ[R] U₂} (d₂ : U₂ →ₗ[R] U₃) (e₁ : W₁ →ₗ[R] W₂) (e₂ : W₂ →ₗ[R] W₃) {f₁ : W₁ →ₗ[R] U₁} {f₂ : W₂ →ₗ[R] U₂} (f₃ : W₃ →ₗ[R] U₃) {X} (Y Z)
    (dd : ∀ v, d₂ (d₁ v) = 0) (left : ∀ v, f₂ (e₁ v) = d₁ (f₁ v)) (right : ∀ v, f₃ (e₂ v) = d₂ (f₂ v)) (zero : Y ≤ f₂.ker) :
    ℓ (f₂.range.comap d₁) (f₁.range ⊔ X) ≤ ℓ f₃.ker Z + ℓ (Z.comap e₂) (Y ⊔ e₁.range) + ℓ d₁.ker X := by
  refine (ℓ.triangle _ (f₁.range ⊔ d₁.ker) _).trans (add_le_add ?_ (by simpa using ℓ.sup_sup f₁.range d₁.ker f₁.range X))
  refine le_trans (ℓ.mono ?_ ?_) ((ℓ.comap_le d₁ ..).trans ((ℓ.map_le f₂ ..).trans ((ℓ.triangle ..).trans (add_le_add_left (ℓ.comap_le e₂ ..) _))))
  · exact fun c ⟨v, e⟩ => ⟨v, by simp [right, e, dd], e⟩
  rintro c ⟨_, n, e⟩
  obtain ⟨y, m, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 n
  exact Submodule.mem_sup.2 ⟨_, ⟨w, rfl⟩, c - f₁ w, by simpa [← e, left] using zero m, by simp⟩

theorem gauge_le_idx {r p} {X Y : Submodule R U₀} {X' Y' : Submodule R U₁} {η} (f : Idx r p → U₀ →ₗ[R] U₁) (x : ∀ T, ∀ v ∈ X, f T v ∈ X')
    (y : ∀ v, (∀ T, f T v ∈ Y') → v ∈ Y) (l : 0 ≤ p → ℓ X' Y' ≤ η) : ℓ X Y ≤ 2 ^ (r + 1) * η := by
  refine (ℓ.anti_right (Y' := ⨅ T, Y'.comap (f T)) fun v m => y v (by simpa using m)).trans ((ℓ.iInf_le_sum ..).trans ?_)
  grw [sum_le_card_nsmul _ _ η fun T _ => (ℓ.mono_left (x T)).trans ((ℓ.comap_le (f T) X' Y').trans (l (T.2 ▸ by simp))), card_univ, nsmul_eq_mul, Fintype.card_subtype_le]
  simp

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  (𝔸 𝔸' : Axes 𝒜 r) {R : Type} [Ring R] (M : GrMod 𝒜 (ModuleCat.{0} R)) {a a' b b' c g : G} {p p' q q' : ℤ} {s : B} {η : ℝ≥0∞}

@[simps] def cross (p q q' : ℤ) (a b : G) : (Idx r q → Idx r p → M.obj a) →ₗ[R] Idx r q' → Idx r p → M.obj b where
  toFun v S T := delta 𝔸 M q q' a b (v · T) S
  map_add' v w := funext₂ fun S T => congrFun (map_add (delta 𝔸 M q q' a b) (v · T) (w · T)) S
  map_smul' c v := funext₂ fun S T => congrFun (map_smul (delta 𝔸 M q q' a b) c (v · T)) S

variable {𝔸 𝔸' M} in
theorem delta_cross (e : a + 𝔸.h = b) (f : a + 𝔸'.h = a') (v) :
    (delta 𝔸' M p p' b b').compLeft _ (cross 𝔸 M p q q' a b v) = cross 𝔸 M p' q q' a' b' ((delta 𝔸' M p p' a a').compLeft _ v) := by
  ext S T
  simp only [LinearMap.compLeft_apply, comp_apply, cross_apply, delta_apply, map_sum, act_act (coef_mem _ _) e, act_act (coef_mem _ _) f]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [Subring.mem_center_iff.1 (Subtype.prop _)])

variable [BigLength R]

def mixed (q p : ℤ) (a : G) : ℝ≥0∞ := ParametrisedFamilies.gauge R ((pi .univ fun _ => bounds 𝔸' M p (a + 𝔸.h)).comap (cross 𝔸 M p q (q + 1) a _))
  ((pi .univ fun _ => bounds 𝔸' M p a) ⊔ (cross 𝔸 M p (q - 1) q (a - 𝔸.h) a).range)

def kernelCokernelLength₂ (a b : G) (s : B) : ℝ≥0∞ := ParametrisedFamilies.gauge R (M.act a b s).hom.ker ⊥ + ParametrisedFamilies.gauge R ⊤ (M.act a b s).hom.range

def reached (m : ℕ) (p : ℤ) (b : G) := ⨆ w ∈ 𝒜 (m • 𝔸.h), (cycles 𝔸' M p (b - m • 𝔸.h)).map (times r M p _ b w)

def torsion (n m : ℕ) (p : ℤ) (a : G) := ⨅ w ∈ 𝒜 (m • 𝔸.h), (reached 𝔸 𝔸' M n p (a + m • 𝔸.h)).comap (times r M p a _ w)

variable {𝔸 𝔸' M}

theorem mixed_le (e : b + 𝔸'.h = a + 𝔸.h) :
    mixed 𝔸 𝔸' M q (p + 1) a ≤ 2 ^ (r + 1) * homol 𝔸' M p (b + 𝔸.h) + mixed 𝔸 𝔸' M (q + 1) p b + 2 ^ (r + 1) * homol 𝔸 M q a := by
  have f : b - 𝔸.h + 𝔸'.h = a := by grind
  rw [mixed, bounds_eq rfl e, bounds_eq rfl f, ← LinearMap.range_compLeft, ← LinearMap.range_compLeft]
  refine (zigzag _ (cross 𝔸 M _ _ (q + 1 + 1) _ (b + 𝔸.h + 𝔸'.h)) (cross 𝔸 M ..) (cross 𝔸 M _ _ _ _ (b + 𝔸.h)) ((delta 𝔸' M p ..).compLeft _)
    (pi .univ fun _ => bounds 𝔸' M p _) (pi .univ fun _ => bounds 𝔸' M p _) (fun v => funext₂ fun S T => congrFun (delta_delta rfl rfl rfl (by grind) (v · T)) S)
    (delta_cross (sub_add_cancel ..) f) (delta_cross rfl e) fun v m => funext fun S => ?_).trans (add_le_add_three ?_ ?_ ?_)
  · obtain ⟨w, k⟩ := m S trivial
    exact (congrArg _ k.symm).trans (delta_delta (sub_add_cancel ..) rfl (sub_add_cancel ..) e w)
  · exact gauge_le_idx _ (X' := cycles 𝔸' M p _) .proj (fun T _ z => congrFun z T) (fun _ m T _ => m T) fun _ => le_rfl
  · rw [mixed]; generalize k : q + 1 - 1 = o
    obtain rfl : q = o := by omega
    rfl
  refine gauge_le_idx _ (X' := cycles 𝔸 M q a) (Y' := bounds 𝔸 M q a) (fun T : Idx r (p + 1) => (LinearMap.proj T).compLeft _)
    (fun T _ z => funext fun S => congrFun₂ z S T) (fun _ m => ?_) fun _ => le_rfl
  choose w k using m
  exact ⟨fun S T => w T S, funext₂ fun S T => congrFun (k T) S⟩

theorem socle_le : ParametrisedFamilies.gauge R (⨅ i, (bounds 𝔸' M p (a + 𝔸.h)).comap (times r M p a _ (𝔸.x i))) (bounds 𝔸' M p a) ≤ mixed 𝔸 𝔸' M 0 p a := by
  refine le_trans ((ParametrisedFamilies.gauge R).mono ?_ fun v m => ?_) ((ParametrisedFamilies.gauge R).comap_le (.pi fun _ => .id) ..)
  · intro v m S _
    refine Set.mem_of_eq_of_mem (funext fun T => ?_) (Submodule.sum_mem _ fun i (_ : i ∈ S.1) => zsmul_mem (mem_comap.1 ((mem_iInf _).1 m i)) (Koszul.sign i S.1))
    exact (congrFun (delta_part (𝔸 := 𝔸) (p := 0) rfl rfl fun _ => v T) S).trans (by simp [Sheaf.kos_apply])
  have : IsEmpty (Idx r (0 - 1)) := ⟨fun ⟨_, _⟩ => by omega⟩
  obtain ⟨y, m, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 m
  rw [Subsingleton.elim w 0, map_zero, add_zero] at e
  exact (e ▸ m) ⟨∅, rfl⟩ trivial

theorem reached_le {m} (f : M.obj (a + m • 𝔸.h) →ₗ[R] M.obj b) (mul : ∀ w ∈ 𝒜 (m • 𝔸.h), ∃ t ∈ Ideal.span (.range 𝔸'.x), ∀ v, f (M.act a _ w v) = M.act a b t v)
    (ker : ParametrisedFamilies.gauge R f.ker ⊥ ≤ η) (last : 1 ≤ p → ∃ a' b', a' + 𝔸'.h = a + m • 𝔸.h ∧ b' + 𝔸'.h = b ∧ ∃ u : M.obj a' →ₗ[R] M.obj b',
      ParametrisedFamilies.gauge R ⊤ u.range ≤ η ∧ ∀ i v, f (M.act _ _ (𝔸'.x i) v) = M.act _ _ (𝔸'.x i) (u v)) :
    ParametrisedFamilies.gauge R (reached 𝔸 𝔸' M m p (a + m • 𝔸.h)) (bounds 𝔸' M p _) ≤ 2 ^ (r + 1) * η + 2 ^ (r + 1) * η := by
  refine ((ParametrisedFamilies.gauge R).triangle _ (bounds 𝔸' M p _ ⊔ (f.compLeft _).ker) _).trans (add_le_add ?_ ?_); swap
  · rw [QuaternionForms.Gauge.self_sup]
    exact gauge_le_idx _ (X' := f.ker) (Y' := ⊥) .proj (fun T _ z => congrFun z T) (fun v m => (funext m : v = 0) ▸ zero_mem _) fun _ => ker
  rw [← comap_map_eq, reached, add_sub_cancel_right]
  refine le_trans ((ParametrisedFamilies.gauge R).mono_left (iSup₂_le fun w m => map_le_iff_le_comap.2 fun v z => ?_)) (((ParametrisedFamilies.gauge R).comap_le _ (bounds 𝔸' M p b) _).trans ?_)
  · obtain ⟨t, m, e⟩ := mul w m
    exact Set.mem_of_eq_of_mem (s := (bounds 𝔸' M p b : Set _)) (funext fun T => e (v T)) (times_mem_of_span z m)
  obtain l | l := lt_or_ge p 1
  · have : IsEmpty (Idx r (p - 1)) := ⟨fun ⟨_, _⟩ => by omega⟩
    rw [bounds, Subsingleton.elim (delta ..) 0]; simp
  obtain ⟨a', b', x, y, u, coker, comm⟩ := last l
  rw [bounds_eq (sub_add_cancel p 1) x, bounds_eq (sub_add_cancel p 1) y]
  refine le_trans ((ParametrisedFamilies.gauge R).mono (LinearMap.range_eq_map _).le ?_) (((ParametrisedFamilies.gauge R).map_le _ ⊤ (u.compLeft _).range).trans
    (gauge_le_idx _ (X' := ⊤) .proj (by simp) (fun _ m => by rw [LinearMap.range_compLeft]; exact fun T _ => m T) fun _ => coker))
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  refine ⟨_, ⟨w, rfl⟩, ?_⟩
  obtain ⟨w, rfl⟩ := part_surjective _ _ w
  rw [delta_part (sub_add_cancel ..) x]
  exact .trans (by ext; simp [Sheaf.kos_apply, comm]) (delta_part (sub_add_cancel ..) y (u <| w ·)).symm

theorem torsion_le {n} (m : ℕ) (base : ParametrisedFamilies.gauge R (reached 𝔸 𝔸' M n p (a + m • 𝔸.h)) (bounds 𝔸' M p _) ≤ η) (l : ∀ k < m, mixed 𝔸 𝔸' M 0 p (a + k • 𝔸.h) ≤ η) :
    ParametrisedFamilies.gauge R (torsion 𝔸 𝔸' M n m p a) (bounds 𝔸' M p a) ≤ (r + 2) ^ m * η := by
  induction m generalizing a with
  | zero =>
    unfold torsion
    rw [zero_smul, add_zero] at base ⊢
    have e : times r M p a a 1 = .id := LinearMap.ext fun v => funext fun T => by simp
    rw [pow_zero, one_mul]
    refine le_trans ((ParametrisedFamilies.gauge R).mono_left ((iInf₂_le 1 (SetLike.one_mem_graded 𝒜)).trans ?_)) base
    rw [e, comap_id]
  | succ m ih =>
    have e (k : ℕ) : a + (k + 1) • 𝔸.h = a + 𝔸.h + k • 𝔸.h := by module
    specialize ih (a := a + 𝔸.h) (by rwa [← e]) fun k _ => e k ▸ l _ (by omega)
    refine ((ParametrisedFamilies.gauge R).triangle ..).trans ((add_le_add (((ParametrisedFamilies.gauge R).iInf_le_sum ..).trans (sum_le_card_nsmul _ _ _ fun i _ =>
      le_trans ((ParametrisedFamilies.gauge R).mono_left fun v k => ?_) (((ParametrisedFamilies.gauge R).comap_le ..).trans ih))) (socle_le.trans (by simpa using l 0 (by simp) : _ ≤ η))).trans ?_)
    · rw [torsion, e] at k
      simp only [torsion, mem_iInf, mem_comap] at k ⊢
      intro w n
      convert k (w * 𝔸.x i) (succ_nsmul 𝔸.h m ▸ SetLike.mul_mem_graded n (𝔸.mem i)) using 1
      ext; simp [act_act (𝔸.mem i) rfl, mul_assoc]
    exact (add_le_add_right (le_mul_of_one_le_left' (one_le_pow₀ (n := m) (a := (r + 2 : ℝ≥0∞)) (le_add_left one_le_two))) _).trans_eq (by simp; ring)

theorem cycles_le (m) : cycles 𝔸' M p a ≤ torsion 𝔸 𝔸' M m m p a :=
  le_iInf₂ fun w m => by rw [← map_le_iff_le_comap, reached, add_sub_cancel_right]; exact le_iSup₂_of_le w m le_rfl

def axesCostRecursionConstant (r m : ℕ) : ℕ → ℕ
  | 0 => 2 ^ (r + 1) + 2 ^ (r + 1)
  | p + 1 => 2 ^ (r + 1) * ((r + 2) ^ m * axesCostRecursionConstant r m p) + axesCostRecursionConstant r m p + 2 ^ (r + 1)

theorem axesCostRecursionConstant_mono (r m) : Monotone (axesCostRecursionConstant r m) := monotone_nat_of_le_succ fun _ => le_add_right le_add_self

theorem homol_le {m p : ℕ}
    (reg : ∀ k q l : ℕ, k ≤ (p + 1) * (m + 2) → l ≤ p → homol 𝔸 M q (c + k • 𝔸.h + l • 𝔸'.h + q • 𝔸.h) ≤ η)
    (inv : ∀ k ≤ (p + 1) * (m + 2), ∀ l ≤ p, ParametrisedFamilies.gauge R (reached 𝔸 𝔸' M m l (c + k • 𝔸.h + l • 𝔸'.h + m • 𝔸.h)) (bounds 𝔸' M l _) ≤ 2 ^ (r + 1) * η + 2 ^ (r + 1) * η) :
    homol 𝔸' M p (c + p • 𝔸'.h) ≤ (r + 2) ^ m * (axesCostRecursionConstant r m (p + 1) * η) := by
  have step (l) (le : l ≤ p) (h : ∀ k q : ℕ, k + q + l * (m + 2) ≤ (p + 1) * (m + 2) → mixed 𝔸 𝔸' M q l (c + k • 𝔸.h + l • 𝔸'.h + q • 𝔸.h) ≤ axesCostRecursionConstant r m (l + 1) * η)
      (k : ℕ) (n : k + m + l * (m + 2) ≤ (p + 1) * (m + 2)) : homol 𝔸' M l (c + k • 𝔸.h + l • 𝔸'.h) ≤ (r + 2) ^ m * (axesCostRecursionConstant r m (l + 1) * η) := by
    refine ((ParametrisedFamilies.gauge R).mono_left (cycles_le m)).trans (torsion_le m ((inv k (by omega) l le).trans ?_) fun j _ => ?_)
    · grw [← axesCostRecursionConstant_mono r m (Nat.zero_le _)]; simp [axesCostRecursionConstant, add_mul]
    convert h (k + j) 0 (by omega) using 2; module
  suffices ∀ l ≤ p, ∀ k q : ℕ, k + q + l * (m + 2) ≤ (p + 1) * (m + 2) → mixed 𝔸 𝔸' M q l (c + k • 𝔸.h + l • 𝔸'.h + q • 𝔸.h) ≤ axesCostRecursionConstant r m (l + 1) * η by
    simpa using step p le_rfl (this p le_rfl) 0 (by nlinarith)
  intro l le k q n
  induction l generalizing k q with
  | zero =>
    have : IsEmpty (Idx r (-1)) := ⟨fun ⟨_, _⟩ => by omega⟩
    have x := mixed_le (𝔸 := 𝔸) (𝔸' := 𝔸') (M := M) (q := q) (p := -1) (a := c + k • 𝔸.h + 0 • 𝔸'.h + q • 𝔸.h) (sub_add_cancel ..)
    have y a : homol 𝔸' M (-1) a = 0 := QuaternionForms.Gauge.eq_zero _ (Subsingleton.elim ..).le
    have z q a : mixed 𝔸 𝔸' M q (-1) a = 0 := QuaternionForms.Gauge.eq_zero _ (Subsingleton.elim ..).le
    rw [y, z, neg_add_cancel] at x
    grw [Nat.cast_zero, x, reg k q 0 (by omega) le, axesCostRecursionConstant]
    simp [add_mul]
  | succ l ih =>
    rw [add_one_mul] at n
    specialize ih (by omega)
    refine (mixed_le (p := l) (b := c + k • 𝔸.h + l • 𝔸'.h + (q + 1) • 𝔸.h) (by module)).trans ((add_le_add_three (mul_le_mul_right
      (le_of_eq_of_le (congrArg _ (by module)) (step l (by omega) ih (k + q + 2) (by omega))) _) (ih k (q + 1) (by omega)) (mul_le_mul_right (reg k q _ (by omega) le) _)).trans_eq ?_)
    rw [axesCostRecursionConstant.eq_2 r m (l + 1)]; push_cast; ring

end FormsAsCovers.Summit.Robustness.Hodge
