import Gln.GaussianModel.RankTwo.Planes.Polynomials.Frame

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Polynomial Finset Topology
open GaussianFoundations.Motives (Qbar)
attribute [local irreducible] modByMonic divByMonic
variable {τ : Scale} {κ κ' : Type} [Finite κ] [Finite κ'] {R : (τ → Qbar) → Prop} {f m : τ → Qbar[X]} {Q Q' : Width τ} {t v ε θ : ℝ}
  {S T : τ → Qbar[X] → Qbar[X]} {L : Lin} {k : τ → ℕ} {n : ℕ}

theorem coeff_X_pow_mul_expand {r} (l : r < n) (g : Qbar[X]) (u) : (X ^ r * expand _ n g).coeff u = if u % n = r then g.coeff (u / n) else 0 := by
  induction g using Polynomial.induction_on' with
  | add p q a b => simp only [map_add, mul_add, coeff_add, a, b, ite_add_zero]
  | monomial j a =>
    rw [expand_monomial, X_pow_mul_monomial, coeff_monomial, coeff_monomial, ← ite_and]
    exact if_congr (by rw [and_comm, eq_comm (a := j), Nat.div_mod_unique l.pos]; grind) rfl rfl

theorem expand_div_mod {r} (l : r < n) {m : Qbar[X]} (o : m.Monic) (j) :
    X ^ (r + n * j) /ₘ expand _ n m = X ^ r * expand _ n (X ^ j /ₘ m) ∧ X ^ (r + n * j) %ₘ expand _ n m = X ^ r * expand _ n (X ^ j %ₘ m) := by
  refine div_modByMonic_unique _ _ (o.expand l.pos) ⟨by rw [modByMonic_eq_sub_mul_div]; simp; ring, ?_⟩
  rw [degree_eq_natDegree (o.expand l.pos).ne_zero, degree_lt_iff_coeff_zero, natDegree_expand]
  intro u h
  rw [coeff_X_pow_mul_expand l, coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ o).trans_le (degree_le_of_natDegree_le ((Nat.le_div_iff_mul_le l.pos).2 h))), ite_self]

theorem IsPoly.expand [PolyClosed R] (h : IsPoly R f) (n) : IsPoly R fun i => expand _ n (f i) := (IsOper.subst (pow_mem X_mem_powerRing n)).poly h

namespace Acts
variable {𝒜 : Acts Q R L} {ℬ : Acts Q' R L}

variable (𝒜) in
theorem oper_eq_blocks : 𝒜.oper κ κ' T =
    𝒜.blocks fun i => .of fun p q => (T i (X ^ (q.2 + Q i * Finite.equivFin κ q.1 : ℕ))).coeff (p.2 + Q i * Finite.equivFin κ' p.1) := by
  unfold oper op; congr; ext i p q
  simp only [Matrix.mul_apply, Space.mat, Space.monomials, Matrix.of_apply, Matrix.transpose_apply, ← Equiv.symm_apply_eq]
  simp [operMatrix]

namespace Coarser
variable (c : 𝒜.Coarser ℬ n)
include c

theorem pos : 0 < n := let ⟨i, e⟩ := c.width.exists; Nat.pos_of_mul_pos_right (e ▸ Q'.pos i)

theorem ratio (h : Q.Ratio k t) : Q'.Ratio (fun i => n * k i) t := Tendsto.congr' (c.width.mono fun i e => by simp [e, mul_div_mul_left, c.pos.ne']) h

variable [PolyClosed R]

theorem isMonic (q : IsMonic R Q m t) : IsMonic R Q' (fun i => expand _ n (m i)) t := by
  refine ⟨fun i => (q.1 i).expand c.pos, q.2.expand n, .of_monomials (fun i => divByMonic_linear ((q.1 i).expand c.pos)) fun j s => ?_,
    by simpa only [natDegree_expand, mul_comm] using c.ratio q.4⟩
  exact ((IsPoly.X_pow (s.mono (.of_forall fun i => Nat.mod_le (j i) n))).mul ((q.3.2 (.X_pow (s.mono (.of_forall fun i => Nat.div_le_self (j i) n)))).expand n)).congr
    (.of_forall fun i => by rw [← (expand_div_mod (Nat.mod_lt _ c.pos) (q.1 i) _).1, Nat.mod_add_div])

variable [Q.Linear] [Q'.Linear]

theorem oper_eq (h : IsOper R T) (h' : IsOper R S) (e : ∀ i j, ∀ r < n, S i (X ^ (r + n * j)) = X ^ r * expand _ n (T i (X ^ j))) :
    𝒜.oper κ κ' T = ℬ.oper κ κ' S := by
  have en {T} (h : IsOper R T) (Q : Width τ) [Q.Linear] (k k' : ℕ) : Entries R fun i => .of fun u v : Fin (Q i) => (T i (X ^ (v + Q i * k))).coeff (u + Q i * k') :=
    .of_nat (fun i u v => (T i (X ^ (v + Q i * k))).coeff (u + Q i * k')) fun u v _ l =>
      (h.2 (.X_pow (((Width.Linear.short (Q := Q)).mul (k + 1)).mono (l.mono fun _ _ => by nlinarith)))).2 _
  suffices ∀ k k' : ℕ, (𝒜.act fun i => .of fun u v => (T i (X ^ (v + Q i * k))).coeff (u + Q i * k')) =
      ℬ.act fun i => .of fun u v => (S i (X ^ (v + Q' i * k))).coeff (u + Q' i * k') by
    simp only [oper_eq_blocks, blocks, Matrix.submatrix, Matrix.of_apply, this]
  intro k k'
  refine (c.act_eq (fun i u v => (T i (X ^ (v + Q i * k))).coeff (u + Q i * k')) (en h Q k k')).trans
    (ℬ.act_congr (en h' Q' k k') (c.width.mono fun i w => ?_)).symm
  ext ⟨u, _⟩ ⟨v, _⟩
  simp only [Matrix.of_apply]
  rw [← Nat.mod_add_div (v + _) n, e _ _ _ (Nat.mod_lt _ c.pos), coeff_X_pow_mul_expand (Nat.mod_lt _ c.pos)]
  simp only [w, mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ c.pos]

theorem mul_eq (p : IsPoly R f) : 𝒜.mul κ f = ℬ.mul κ fun i => expand _ n (f i) := c.oper_eq (.mul p) (.mul (p.expand n)) fun _ _ _ _ => by simp; ring

theorem rem_eq (q : IsMonic R Q m t) : 𝒜.rem κ m = ℬ.rem κ fun i => expand _ n (m i) :=
  c.oper_eq q.rem (c.isMonic q).rem fun i j _ l => (expand_div_mod l (q.1 i) j).2

variable [Ranked L]

theorem cut_eq (z : 0 ≤ v) : 𝒜.cut κ v = ℬ.cut κ v := by
  rw [𝒜.cut_eq, c.rem_eq (.X_pow (Q.ratio_len z)), ← ℬ.rem_X_pow (c.ratio (Q.ratio_len z))]; simp [pow_mul]

theorem polys_eq (z : 0 ≤ v) : 𝒜.polys κ v = ℬ.polys κ v := by rw [polys, c.cut_eq z, polys]

theorem multiples_eq (q : IsMonic R Q m t) (z : 0 ≤ v) : 𝒜.multiples κ v m = ℬ.multiples κ v fun i => expand _ n (m i) := by
  rw [multiples, c.polys_eq z, c.rem_eq q, multiples]

theorem dist_kernel_le (p : n.Prime) (y : ℤ) (z : 0 ≤ ε) (z' : 0 ≤ θ) (l : ε ≤ v) (l' : v ≤ Nat.card κ) (k : ℬ.Kills fun i => n ^ Q.len θ i) :
    dist (𝒜.kernel κ v y ε) (ℬ.kernel κ v y ε) ≤ 2 * θ := by
  obtain ⟨g, e⟩ : C (n : ℤ) ∣ (X - C y) ^ n - expand _ n (X - C y) := (C_dvd_iff_dvd_coeff ..).2 fun j => by
    have := Fact.mk p
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom _), ← coeff_map, Polynomial.map_sub, map_expand, ZMod.expand_card]; simp
  replace e : expand _ n (X - C (y : Qbar)) + C (n : Qbar) * g.map (Int.castRingHom _) = (X - C (y : Qbar)) ^ n := by
    simpa using congrArg (Polynomial.map (Int.castRingHom Qbar)) (add_eq_of_eq_sub' e.symm)
  have G : g.map (Int.castRingHom _) ∈ powerRing R := mem_powerRing (by simp)
  obtain ⟨u, w, -, b, h⟩ := exists_add_pow (R := R) (a := expand _ n (X - C (y : Qbar)))
    (by simpa using sub_mem (pow_mem X_mem_powerRing n) (intCast_mem (powerRing R) y)) (MulMemClass.mul_mem (Powers.nat n).mem G) (Q.short_len ε) (Q.short_len θ)
  have q : IsMonic R Q _ _ := .root (.int y) z
  have q' := IsMonic.pow (R := R) (.int y) (c.ratio (Q.ratio_len z))
  have q'' := IsMonic.pow (R := R) (.int y) (c.ratio (Q.ratio_add (Q.ratio_len z) (Q.ratio_len z')))
  rw [𝒜.kernel_eq (.int y) z, ℬ.kernel_eq (.int y) z, c.multiples_eq q (z.trans l), multiples.eq_1 ℬ κ v (Q'.root _ _), ← ℬ.rem_pow (.int y) (c.ratio (Q.ratio_len z))]
  exact ℬ.dist_multiples_le (c.isMonic q) q' q'' z' l l' (ℬ.rem_rem_of_kills k (c.isMonic q) q'' (b.mul (G (Q.short_len θ)))
    (.of_forall fun i => ⟨u i, by rw [pow_mul, ← e, ← h, Width.root, map_pow, map_pow, mul_pow]; ring⟩))
    (ℬ.rem_rem q' q'' (.of_forall fun i => pow_dvd_pow _ (by nlinarith)))

end Coarser
end Acts

variable [World L] {W : AllFields τ L} {V : L.Div}

theorem Acts.Coarser.mod [Reductions L] {F : Frame W Q} {F' : Frame W Q'} (c : F.Coarser F'.toActs n) (V) : (F.mod V).Coarser (F'.mod V) n :=
  ⟨c.1, fun a e => congrArg (redMap V) (c.2 a (e.mono fun _ h => h.adm))⟩

theorem Acts.Coarser.map {L L' : Lin} {𝒜 : Acts Q R L} {ℬ : Acts Q' R L} (c : 𝒜.Coarser ℬ n) (φ : Hom L L') : (𝒜.map φ).Coarser (ℬ.map φ) n :=
  ⟨c.1, fun a e => congrArg φ.onMap (c.2 a e)⟩

theorem Acts.Coarser.distAt_kernel_le [Reductions L] [Q.Linear] [Q'.Linear] {F : Frame W Q} {F' : Frame W Q'} {p : Nat.Primes} (c : F.Coarser F'.toActs p) (y : ℤ)
    (o : PosDiv V) (z : 0 ≤ ε) (z' : 0 ≤ θ) (l : ε ≤ v) (l' : v ≤ Nat.card κ) (d : V ≤ (θ * Q.scale * Real.log p) • W.splitting.div p) :
    distAt V (F.kernel κ v y ε) (F'.kernel κ v y ε) ≤ 2 * θ := by
  have := fact_infty o.1 d
  rw [distAt_eq o, F.red_kernel (.int y) z l l', F'.red_kernel (.int y) z l l']
  exact (c.mod V).dist_kernel_le p.2 y z z' l l' (F'.kills o (AllFields.vanishes_prime_pow p (Q.ratio_N (Q.ratio_len z')) o.1 d))

namespace Levels
variable (Λ : Levels W) {l : ℝ}

theorem finite : Λ.sites.Finite := Λ.sites_frame 1 ▸ (Λ.frame 1).finite

theorem on_kernel {c} : On Λ.sites ((Λ.frame l).kernel κ v c ε) := Λ.sites_frame l ▸ (Λ.frame l).on_kernel

theorem polys_eq (p : 0 < l) (p' : 0 < n) (z : 0 ≤ v) : (Λ.frame (n * l)).polys κ v = (Λ.frame l).polys κ v := ((Λ.coarser p p').polys_eq z).symm

theorem ht_kernel_le (p : 0 < l) (y : ℚ) (z : 0 ≤ v) (z' : 0 ≤ ε) :
    ht ((Λ.frame l).kernel κ v y ε) ≤ ε * (v * l * (Real.log (max |y.num| y.den) + Real.log 2)) :=
  ((Λ.frame l).ht_kernel_le z z').trans (by rw [Λ.scale_width p]; gcongr; exact degree_taylorSize_le y)

theorem distAt_kernel_le [Reductions L] (p : Nat.Primes) (y : ℤ) (pos : 0 < l) (o : PosDiv V) (z : 0 ≤ ε) (z' : 0 ≤ θ) (h : ε ≤ v) (h' : v ≤ Nat.card κ)
    (d : V ≤ (θ * Real.log p) • W.splitting.div p) : distAt V ((Λ.frame l).kernel κ v y ε) ((Λ.frame ((p : ℕ) * l)).kernel κ v y ε) ≤ 2 * (θ / l) :=
  (Λ.coarser pos p.2.pos).distAt_kernel_le y o z (by positivity) h h' (by rwa [Λ.scale_width pos, div_mul_cancel₀ _ pos.ne'])

def map {L' : Lin} [World L'] (φ : Ext L L') : Levels (W.map φ) :=
  ⟨Λ.width, fun l => (Λ.frame l).map φ, Λ.sites, Λ.sites_frame, Λ.scale_width, fun p p' => (Λ.coarser p p').map φ.toHom⟩

end Levels
end RankTwoForms.Planes
