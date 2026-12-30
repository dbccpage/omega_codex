import Gln.GaussianModel.RankTwo.Points.Grid.RowLength

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations Maass Filter Topology TensorProduct Function ValuedField Finset
open Module (End)

variable {n e Q Q' : ℕ} {p : RayPrime}

def ContainsScaledPolynomials (l m : ℕ) (U : Submodule (LocalRingAtPrime p) (Fin Q → LocalRingAtPrime p)) : Prop :=
  ∀ i < m, ∀ k ≤ l * i, ∃ h : k < Q, ((p : ℕ) : LocalRingAtPrime p) ^ i • Pi.single (⟨k, h⟩ : Fin Q) 1 ∈ U

theorem exists_of_mem_ring {A : Type} [CommRing A] {_ : Algebra (LocalRingAtPrime p) A} {a b : Side n} (row : a.Good e p) (col : b.Good e p)
    (l : b.d ≤ Q') {m y : ℕ} {U} (hU : ContainsScaledPolynomials (p := p) (Q := Q) a.ℓ m U) {ε : (LocalRingAtPrime p)ˣ} (t u x w f : A) (E : (Fin Q → LocalRingAtPrime p) ⊗[LocalRingAtPrime p] (Fin Q' → LocalRingAtPrime p) →ₗ[LocalRingAtPrime p] A)
    (tmul : ∀ f g, E (f ⊗ₜ g) = evalAt _ _ (ε.1 • -w) f * evalAt _ _ x g) (hw : w * (u - y) = 1) (nil : (x - y) ^ b.d = 0) (unit : IsUnit (x ^ b.ℓ - u ^ a.ℓ))
    (mul : t * (x ^ b.ℓ - u ^ a.ℓ) = (p : ℕ)) (h : f ∈ ring (LocalRingAtPrime p) b.ℓ a.ℓ e t x u) (_ : Module.Finite (LocalRingAtPrime p) A) :
    ∃ v ∈ (TensorProduct.map (onto (Fin Q → LocalRingAtPrime p) U) (1 : End (LocalRingAtPrime p) (Fin Q' → LocalRingAtPrime p))).range,
      ∃ g, ((u - y) ^ a.ℓ) ^ e * E v - (p : ℕ) ^ (e + e) * f = (p : ℕ) ^ m * g := by
  let G : Submonoid A := ⟨⟨{f | ∃ i k j, k ≤ a.ℓ * i ∧ f = (p : ℕ) ^ i * (-w) ^ k * x ^ j}, by
    rintro _ _ ⟨i, k, j, l, rfl⟩ ⟨i', k', j', l', rfl⟩; exact ⟨i + i', k + k', j + j', by linarith, by ring⟩⟩, 0, 0, 0, by simp⟩
  let S := Algebra.adjoin (LocalRingAtPrime p) (G : Set A)
  have gen (j) : ∀ k ≤ a.ℓ, j ≤ k → (p : ℕ) * w ^ k * u ^ j ∈ S := by
    induction j with
    | zero =>
      intro k l _
      convert S.mul_mem (Algebra.subset_adjoin ⟨1, k, 0, by simpa, rfl⟩) (pow_mem (S.neg_mem S.one_mem) k) using 1
      simp [mul_assoc, ← mul_pow]
    | succ j ih =>
      rintro (_ | k) l h; omega
      convert add_mem (ih k (by omega) (by omega)) (mul_mem (ih _ l (by omega)) (natCast_mem S y)) using 1
      linear_combination (p : ℕ) * w ^ k * u ^ j * hw
  have : S.toSubmodule ≤ (E ∘ₗ TensorProduct.map (onto (Fin Q → LocalRingAtPrime p) U) (1 : End (LocalRingAtPrime p) (Fin Q' → LocalRingAtPrime p))).range ⊔
      (LinearMap.mulLeft (LocalRingAtPrime p) ((p : ℕ) ^ m : A)).range := (Algebra.adjoin_toSubmodule_le _).2 <| by
    rw [G.closure_eq]; rintro _ ⟨i, k, j, le, rfl⟩
    obtain h | h := lt_or_ge i m
    · obtain ⟨_, f, h⟩ := (hU i h k le).imp fun _ m => (range_onto U).ge (U.smul_mem (ε⁻¹.1 ^ k) m)
      obtain ⟨g, h'⟩ := (range_evalAt x).ge <| below_mono l <|
        mem_below_of_pow (c := (y : LocalRingAtPrime p)) (by rwa [map_natCast]) (pow_mem (Algebra.self_mem_adjoin_singleton _ x) j)
      refine Submodule.mem_sup_left ⟨f ⊗ₜ g, (tmul _ g).trans ?_⟩
      rw [h, h', map_smul, map_smul, evalAt_single, smul_comm, ← smul_pow, smul_smul, ε.inv_mul, one_smul, prime_pow_smul]
    obtain ⟨i, rfl⟩ := exists_add_of_le h
    exact Submodule.mem_sup_right ⟨(p : ℕ) ^ i * (-w) ^ k * x ^ j, by rw [LinearMap.mulLeft_apply]; ring⟩
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨g, rfl⟩, h⟩ := Submodule.mem_sup.1 <| this <| mul_mem_of_mem_ring (S := S) (w := w ^ a.ℓ) p.2 col.level row.level
    (pow_eq_zero_of_le col.le nil) unit mul (by rw [← mul_pow, hw, one_pow]) (Algebra.subset_adjoin ⟨0, 0, 1, by simp⟩) (gen · _ le_rfl) h
  have := congrArg (fun x => (x ^ a.ℓ) ^ e) hw; simp only [mul_pow, one_pow, LinearMap.comp_apply, LinearMap.mulLeft_apply] at this h
  exact ⟨_, ⟨v, rfl⟩, -(((u - y) ^ a.ℓ) ^ e * g), by linear_combination ((u - y) ^ a.ℓ) ^ e * h + (p : ℕ) ^ (e + e) * f * this⟩

theorem Net.column_dominated {a b : Side n} {Z : Fin n → Fin n → Submodule (LocalRingAtPrime p) ((Fin Q → LocalRingAtPrime p) ⊗[LocalRingAtPrime p] (Fin Q' → LocalRingAtPrime p))} (N : Net e p a b Z)
    (l : b.d ≤ Q') (c) {z : Fin n → LocalRingAtPrime p} (hz : ∀ r, z r * (b.pt c - a.pt r) = LocalRingAtPrime.muInv p) (s) {m} {U : Submodule (LocalRingAtPrime p) (Fin Q → LocalRingAtPrime p)} (hU : ContainsScaledPolynomials a.ℓ m U) :
    Dominated s (((p : ℕ) : LocalRingAtPrime p) ^ m) (((p : ℕ) : LocalRingAtPrime p) ^ (e + e) • 1 : End (LocalRingAtPrime p) _).range (Z · c)
      (TensorProduct.map (onto (Fin Q → LocalRingAtPrime p) U) (1 : End (LocalRingAtPrime p) (Fin Q' → LocalRingAtPrime p))).range
        fun r => (TensorProduct.map (jet Q (z r) a.d) (jet Q' (b.pt c : LocalRingAtPrime p) b.d)).ker := by
  choose w hw using show ∀ r, ∃ w, w * (N.u r c - b.pt c) = 1 from N.swap.exists_inv c
  let u := (N.u · c); let x := (N.x · c)
  have nil (r) : (((LocalRingAtPrime.muInv p).1 • -w) r - algebraMap _ _ (z r)) ^ a.d = 0 := zero_dvd_iff.1 <| N.u_pow r c ▸ pow_dvd_pow_of_dvd ⟨-(w r * algebraMap _ _ (z r)), by
    have hz := congrArg (algebraMap _ (N.T r c)) (hz r); simp only [map_mul, map_sub, map_natCast] at hz
    change (LocalRingAtPrime.muInv p).1 • -w r - _ = _; rw [Algebra.smul_def]; linear_combination w r * hz + algebraMap _ _ (z r) * hw r⟩ _
  have nil' (r) : (N.x r c - algebraMap _ _ (b.pt c : LocalRingAtPrime p)) ^ b.d = 0 := by rw [map_natCast, N.x_pow]
  obtain ⟨φ, E, eq, tmul, -⟩ := exists_jet_maps Q Q' ((LocalRingAtPrime.muInv p).1 • -w) x nil nil'
  simp only [← N.ker_eval]
  refine .of_maps (N.surjective · c) (fun r => .mulLeft _ (((N.u r c - b.pt c) ^ a.ℓ) ^ e) ∘ₗ φ r) ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨v', m, g, h⟩ := exists_of_mem_ring (y := b.pt c) N.row N.col l hU (-N.t · c) u x w (N.eval · c v) E tmul (funext hw) (funext (N.x_pow · c))
    (Pi.isUnit_iff.2 (N.swap.isUnit c)) (funext (N.swap.t_mul c)) ((N.swap.mem_ring_at (fun _ => c) id).2 ⟨v, fun _ => rfl⟩) (by exact finite_pi (R := LocalRingAtPrime p) (T := (N.T · c)))
  refine ⟨v', m, fun r _ => ⟨g r, ?_⟩⟩
  rw [LinearMap.comp_apply, eq, LinearMap.smul_apply, map_smul, prime_pow_smul, prime_pow_smul]; exact congrFun h r

variable {K : Lin} [Tensor K] [ValuedField K] {B : Base} {S S' : Set Site} {M : ℕ} {Θ v : ℝ}

def steps (Θ v : ℝ) : Finset ℝ := (Iic ⌊Θ / (v / 2)⌋₊).image fun k : ℕ => k * (v / 2)

theorem nonneg_of_mem_steps (h : 0 < v) : ∀ t ∈ steps Θ v, 0 ≤ t := forall_mem_image.2 fun _ _ => by positivity

theorem Var.exists_stairs (a : Var B M) (ψ : Rep K B a.Block S) (l : Θ < M) (h : 0 < v) :
    ∃ U, (ψ.mod U = (steps Θ v).sup fun t => twist t (lat (ψ.polys ((t + v) / M)))) ∧ ∀ᶠ j in B.𝒱, ContainsScaledPolynomials (a.ℓ j) (B.nat Θ j) (U j) := by
  let U t j := (cutAt (LocalRingAtPrime (B.p j)) (a.Q j) ⌊(t + v) / M * a.Q j⌋₊).range.map (((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ B.nat t j • 1 : End _ (a.Block j))
  have pos := nonneg_of_mem_steps (Θ := Θ) h; have := a.pos
  refine ⟨(steps Θ v).sup U, ?_, ?_⟩
  · rw [apply_sup_eq_sup_comp ψ.mod (fun U V => ψ.mod_sup U V)
      (by simpa [SetLike.ext_iff, mem_opImage, eq_comm, show ∃ x, x ∈ (ball 0 : K.Mod Unit) from ⟨0, zero_mem _⟩] using! ψ.mod_range 0)]
    refine sup_congr rfl fun t m => ?_
    have := ψ.on_polys ((t + v) / M); have e := ψ.mod_scalar (B.ratio_nat (pos t m))
    rw [← add_zero t, ← twist_ball, add_zero] at e
    convert ψ.mod_map (fun j => (((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ B.nat t j • 1 : End _ (a.Block j)).range) fun j => cutAt _ _ ⌊(t + v) / M * a.Q j⌋₊ using 1
    · simp [U, ← LinearMap.range_comp, LinearMap.comp_smul, LinearMap.smul_comp, Module.End.one_eq_id]
    · rw [e, ψ.lat_polys, ψ.mod_range]; simp [Component.opImage]
  filter_upwards [B.tendsto_N.eventually_gt_atTop 0, a.ratio.eventually_const_lt l, (steps Θ v).eventually_all.2 fun t m =>
    (a.ratio_floor (v := (t + v) / M) (by have := pos t m; positivity)).eventually_const_lt (u := t + v / 2) (by field_simp; linarith)] with j N big step i lt k le
  have below {q : ℕ} (h : (i / B.N j : ℝ) < q / a.ℓ j / B.N j) : k < q := le.trans_lt <| by
    have := a.level_pos j; field_simp at h; rw [mul_comm]; exact mod_cast h
  have top : (i / B.N j : ℝ) ≤ Θ := (div_le_iff₀ (by positivity)).2 (Nat.lt_of_lt_floor lt).le
  have m : ⌊i / B.N j / (v / 2)⌋₊ * (v / 2) ∈ steps Θ v := mem_image_of_mem _ (mem_Iic.2 (by gcongr))
  have lo := (le_div_iff₀ (half_pos h)).1 (Nat.floor_le (a := i / B.N j / (v / 2)) (by positivity))
  have hi := (div_lt_iff₀ (half_pos h)).1 (Nat.lt_floor_add_one (i / B.N j / (v / 2)))
  have small := below (lt_trans (by linarith) (step _ m))
  obtain ⟨d, e⟩ := exists_add_of_le (Nat.floor_le_of_le ((le_div_iff₀ (by positivity)).1 lo))
  refine ⟨below (top.trans_lt big), le_sup (f := U) m j ⟨((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ d • _, Submodule.smul_mem _ _ ⟨Pi.single ⟨k, below (top.trans_lt big)⟩ 1, rfl⟩, ?_⟩⟩
  rw [LinearMap.smul_apply, Module.End.one_apply, smul_smul, ← pow_add, Base.nat, ← e]; congr 1
  ext i; rw [cutAt_apply, ite_eq_left_iff]; intro h; rw [Pi.single_eq_of_ne]; rintro rfl; exact h small

theorem Pair.column_le {E : Pair K B S S' M} {y x : Fin n → B.J → ℕ} (P : E.Plot y x) (c) {z : Fin n → ∀ j, LocalRingAtPrime (B.p j)}
    (hz : ∀ᶠ j in B.𝒱, ∀ r, z r j * (x c j - y r j) = LocalRingAtPrime.muInv (B.p j)) (pos : 0 ≤ Θ) (l : Θ < M) (h : 0 < v) {N} (o : On (S ∪ S')ᶜ N) {A : _ → K.Sub Unit}
    (a : ∀ r, On (S ∪ S')ᶜ (A r)) : n * lenAt univ Θ (lat N) (fun r => E.both.space (P.Z r c) ⊔ A r) ≤
      lenAt univ Θ (((steps Θ v).sup fun t => twist t (lat (E.fst.polys ((t + v) / M)))) ⊓ lat N) (fun r => E.fst.zeros (z r) n ⊔ A r) + 4 * M / n := by
  obtain ⟨U, e, k⟩ := E.a.exists_stairs E.fst l h
  have d := B.ratio_nat (w := 2 * (M / n)); have := E.disjoint; have u := E.snd.on_zeros (x c ·) n; have w (r) := E.fst.on_zeros (z r) n; have := E.fst.lies_mod U
  have i := E.both.len_le_add (((P.net.and hz).and k).mono fun j h => h.1.1.some.column_dominated (Nat.div_le_self ..) c h.1.2 univ h.2)
    B.ratio_nat (B.ratio_add d d) (lat_le_ball N) (by sites) a (exc_top_space_eq_inv_mul_inv P · c)
  simp only [E.space_jets, E.isProd.mod_range E.disjoint, range_onto, Module.End.one_eq_id, LinearMap.range_id, Rep.mod_top, mul_ball_eq, twist_zero,
    sup_comm _ (E.snd.zeros ..), sup_assoc, card_fin] at i
  rw [mul_lat, ← inf_of_le_left (E.fst.mod_le_ball (U := U)), inf_assoc, inf_comm (ball 0), ← lat,
    lenAt_spectator (inf_le_of_right_le (lat_le_ball N)) u (by sites) (by sites), E.b.exc_top_zeros, e] at i
  have : (0 : ℝ) < n := mod_cast c.pos
  grw [i]; apply le_of_eq; generalize lenAt (K := K) _ _ _ _ = q; field_simp; ring

end RankTwoForms.Points.Grid
