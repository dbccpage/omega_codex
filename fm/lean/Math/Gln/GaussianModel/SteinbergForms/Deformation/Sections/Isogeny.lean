import Gln.GaussianModel.SteinbergForms.Deformation.Sections.AlongIsogeny

noncomputable section
namespace SteinbergForms.Deform.Member
open Abelian Sections SteinbergRankThree.Half MvPowerSeries IsLocalRing Function NumberField Topology
open Filter hiding Germ
open Fintype (card)
open scoped ComplexOrder Classical

variable [Datum] {α : Type} [Finite α] {𝕜 : Coef} {c : Col} {S : Setup c} {x x' : Member c α} {π : 𝕜.int} {δ δ' : D'} {j : ℕ} {κ κ' : ℝ}
  {χ χ' : Germ Ix Ix 𝕜.int} {f : (S.model x'.toLat).fibre.Hom (S.model x.toLat).fibre}

theorem comp_eq_pow {ψ ψ'} (a : S.Acts (S.π ^ j • δ) ψ) (a' : S.Acts (S.π ^ j • δ') ψ') (i : δ * δ' = 1) (r : χ.map (S.red 𝕜) = ψ.map S.toQuot)
    (r' : χ'.map (S.red 𝕜) = ψ'.map S.toQuot) : (χ'.map (residue _)).comp (χ.map (residue _)) = .pow (S.q ^ (j + j)) := by
  rw [← Germ.map_comp, S.residue_eq (χ := .pow (S.q ^ (j + j))), Germ.map_pow]
  rw [Germ.map_comp, r, r', ← Germ.map_comp, (a.mul a').unique (by rw [smul_mul_smul_comm, i, ← pow_add]; exact S.acts_pow _), Germ.map_pow, Germ.map_pow]

section
variable (e : algebraMap _ Whole π = S.toInt S.ϖ) (h : Close x x' (S.rep δ) κ) (m : Multiplies (S.rep (S.π ^ j • δ)) f.addr)
  (r : χ.map (S.red 𝕜) = f.germ.map S.toQuot) (o : 0 < κ) (lt : κ < κ')
include e

theorem norm_lt : ‖π.1‖₊ < 1 := congr(‖$(e).1‖₊).trans_lt (S.P.res_eq_zero.1 (res_ϖ S))

theorem dvd_pow {ϖ} (u : Uniformiser ϖ) (N : ℕ) : ϖ ∣ π ^ (N + 1) := (Ideal.mem_span_singleton.1 (u.span.le (not_isUnit_iff.2 (norm_lt e)))).pow (by simp)

include h m r o lt

theorem exists_lift {s s'} (z : f.addr ∘ s' = s) (g : Good π (S.scheme x.toLat) s x.ray) (g' : Good π (S.scheme x'.toLat) s' x'.ray) :
    ∃ ψ : α → Germ Ix Ix 𝕜.int, (∀ a, (ψ a).map (S.red 𝕜) = χ.map (S.red 𝕜)) ∧ ∃ b > 0, ∀ᶠ t : ℝ in atTop, Under (algebraMap _ Whole (π ^ (⌊b * t⌋₊ + 1)))
      ((sec (S.scheme x.toLat) s (x.ray.cls t)).map (pullAt fun a => (ψ a).map (algebraMap _ Whole)).toLinearMap)
      (sec (S.scheme x'.toLat) s' (x'.ray.cls (S.q ^ j * κ' * t))) := by
  subst z
  have p := S.q_pos
  have n := not_isUnit_iff.2 (norm_lt e)
  obtain ⟨χ₀, q⟩ := S.exists_germ f.germ
  have b (ψ : α → Germ Ix Ix 𝕜.int) (k : ∀ a, (ψ a).map (S.red 𝕜) = χ.map (S.red 𝕜)) {K H} (b : Below (f.sys K) ((S.model x'.toLat).fibre.Θ H)) :=
    (under_pullAt (ψ := fun a => (ψ a).map (algebraMap _ Whole)) (χ := fun _ => χ₀.map S.toInt)
      (fun a => (k a).trans (r.trans congr($(q.symm).map S.toQuot))) _).trans (under_of_fibre (span_ϖ S) b q S.toInt s')
  obtain ⟨ψ, k, y, un, ym⟩ := g.exists_lift g' (fun z => toInt_ϖ_ne S (by rw [← e, z, map_zero])) n (fun _ _ => congrArg f.addr) χ
    fun K k => (f.regular k).imp fun H h => ⟨h.1, e ▸ b _ (fun _ => rfl) h.2⟩
  replace k := fun a => k a (S.red 𝕜) ((congrArg (Ideal.Quotient.mk _) e).trans (Ideal.Quotient.mk_singleton_self _))
  simp only [map_pow, e] at un ⊢
  exact ⟨ψ, k, (h.ray_le m).under (by positivity) (by gcongr) fun K H l a z => un.under_pow (local_reg _ s' (toInt_ϖ_ne S)
    fun i => n (isUnit_of_dvd_one (g.dvd (e ▸ i.dvd)))) ym (fun K l => (f.regular l).imp fun H h => ⟨h.1, b ψ k h.2⟩) l a (b ψ k z)⟩

variable [Nonempty α] (g : ∀ k, Good π (S.scheme x.toLat) (x.sites S k) x.ray) (g' : ∀ k, Good π (S.scheme x'.toLat) (x'.sites S k) x'.ray)
  (fin : (χ.map (residue _)).IsFinite) (vol : x'.vol = x.vol)
include g g' fin vol

theorem length_le (small : κ' ^ card Ix < ℓ) (d : (χ.map (residue _)).length ∣ (S.q ^ (j + j)) ^ card Ix) :
    (χ.map (residue _)).length ≤ (S.q ^ j) ^ card Ix := by
  have p := S.q_pos
  obtain ⟨ϖ, u⟩ := exists_uniformiser 𝕜
  obtain ⟨ψ, k, b, -, w⟩ := exists_lift e h m r o lt (h.sites m 0) (g _) (g' _)
  have := le_of_mul_le_mul_right (((g _).near (g' _) u fin (fun a => S.residue_eq (k a)) (fun _ => dvd_pow e u _) (mul_pos (pow_pos p j) (o.trans lt))
    w).1.trans_eq (congrArg _ vol)) x.vol_pos
  replace := this.trans_lt ((mul_pow ..).trans_lt (mul_lt_mul_of_pos_left small (by positivity)))
  norm_cast at this
  simp only [Setup.q, ← pow_mul, ← pow_succ] at d this ⊢
  obtain ⟨i, -, e⟩ := (Nat.dvd_prime_pow Fact.out).1 d
  rw [e] at this ⊢
  exact Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (Fact.out : ℓ.Prime).one_lt).1 this))

theorem moves_of_length {γ : Γ} {ε} (a : S.Acts (S.π ^ j • γ.1.1) f.germ) (one : 1 ≤ κ') (err : 2 * (κ' ^ card Ix - 1) * x.vol < ε)
    (l : (x.series S).field ≤ 𝕜) (l' : (x'.series S).field ≤ 𝕜) (len : (χ.map (residue _)).length = (S.q ^ j) ^ card Ix) :
    Series.Moves S.q S.Lifts (x.series S) (x'.series S) 𝕜 γ ε := by
  have p := S.q_pos
  obtain ⟨ϖ, u⟩ := exists_uniformiser 𝕜
  obtain ⟨N, nl⟩ := exists_pow_lt_of_lt_one (inv_pos.2 ell_pos) (norm_lt e)
  refine ⟨j, fun b => ?_⟩
  have (s : Set.range fun k => x'.sites S (k + j)) := exists_lift e h m r o lt (s' := s) rfl
    (by obtain ⟨_, k, rfl⟩ := s; exact h.sites m k ▸ g k) (by obtain ⟨_, k, rfl⟩ := s; exact g' _)
  choose ψ ψr d d0 w using this
  have := ((x'.finite_sites S).subset (Set.range_comp_subset_range (· + j) _)).to_subtype
  filter_upwards [(@eventually_all _ _ this).2 fun s => ((tendsto_pow_atTop_atTop_of_one_lt S.one_lt_q).const_mul_atTop (d0 s)).eventually_ge_atTop (N * |b|)]
    with k big
  let s : Set.range fun k => x'.sites S (k + j) := ⟨_, k, rfl⟩
  refine ⟨fun a => (ψ s a).map (algebraMap _ Cl), fun z => ⟨⟨𝕜, fun i d => (coeff d (ψ s z i)).2⟩, ?_⟩, ?_⟩
  · obtain ⟨χ₀, q⟩ := S.exists_germ f.germ
    have := (ψr s z).trans (r.trans congr($(q.symm).map S.toQuot))
    exact ⟨χ₀, q ▸ a, _, res_ϖ S, fun i d =>
      S.norm_le_of_eq (x := algebraMap _ _ (coeff d (ψ s z i))) (y := S.toInt (coeff d (χ₀ i))) congr(coeff d ($this i))⟩
  have near := ((g k).near (g' (k + j)) u fin (fun a => S.residue_eq (ψr s a)) (fun _ => dvd_pow e u _) (mul_pos (pow_pos p j) (o.trans lt))
    (h.sites m k ▸ w s)).2 (S.q ^ j) ⟨by positivity, le_mul_of_one_le_right (by positivity) one⟩ (ε * (S.q ^ j) ^ card Ix)
  rw [len] at near
  refine (copies l l' (g k).1 (near ?_) (N := (⌊b * ·⌋₊)) fun t t0 => ?_).mono fun t h => by convert h using 1; ring
  · change _ * x'.vol - _ * x.vol < _
    rw [vol]; convert mul_lt_mul_of_pos_right err (pow_pos (pow_pos p j) (card Ix)) using 1; push_cast; ring
  refine (pow_dvd_pow_of_dvd (b := π ^ N) (Coef.dvd_iff.2 (by simpa using nl.le)) _).trans (pow_mul π .. ▸ pow_dvd_pow _ (Nat.le_succ_of_le (Nat.le_floor ?_)))
  grw [Nat.cast_mul, le_abs_self b, Nat.floor_le (by positivity), ← mul_assoc, big s, mul_assoc]

end

variable (S) in
theorem moves [Nonempty α] (vol : x'.vol = x.vol) : ∀ᶠ 𝕜 : Coef in atTop, ∀ (γ : Γ) (κ ε : ℝ), 1 ≤ κ → κ ^ card Ix < ℓ → 2 * (κ ^ card Ix - 1) * x.vol < ε →
    Close x x' (S.rep γ.1.1) κ → Close x' x (S.rep γ⁻¹.1.1) κ → Series.Moves S.q S.Lifts (x.series S) (x'.series S) 𝕜 γ ε := by
  filter_upwards [x.eventually_good S, x'.eventually_good S, eventually_ge_atTop (x.series S).field, eventually_ge_atTop (x'.series S).field, S.eventually_red]
    with 𝕜 ⟨π, e, g⟩ ⟨π', e', g'⟩ l l' red γ κ ε one small err h h'
  obtain rfl := (g 0).injective (e.trans e'.symm)
  obtain ⟨κ', lt, small, err⟩ := (((continuousAt_pow κ _).eventually_lt_const small).and
    ((by fun_prop : ContinuousAt (fun κ => 2 * (κ ^ card Ix - 1) * x.vol) κ).eventually_lt_const err)).exists_gt
  have o := one_pos.trans_le one
  have int (γ : Γ) : IntegralAt ℓ (baseReducedNorm γ.1.1) := ⟨1, by simp, by simp [show baseReducedNorm γ.1.1 = 1 from congr($(MonoidHom.mem_ker.1 γ.2).1), isIntegral_one]⟩
  obtain ⟨j, ⟨f, m⟩, f', m'⟩ := ((S.exists_hom (int γ) (x'.stable S.integral) h.carries).and (S.exists_hom (int γ⁻¹) (x.stable S.integral) h'.carries)).exists
  have a := S.acts_germ f m
  have a' := S.acts_germ f' m'
  obtain ⟨χ, r⟩ := red _ _ a
  obtain ⟨χ', r'⟩ := red _ _ a'
  have i := comp_eq_pow a a' (by simp) r r'
  have fin := (i ▸ Germ.isFinite_pow _).of_comp
  have fin' := (comp_eq_pow a' a (by simp) r' r ▸ Germ.isFinite_pow _).of_comp
  have q := congrArg Germ.length i
  rw [fin.length_comp rfl, Germ.length_pow] at q
  refine moves_of_length e h m r o lt g g' fin vol a (one.trans lt.le) err l l' ((length_le e h m r o lt g g' fin vol small (Dvd.intro_left _ q)).antisymm
    (Nat.le_of_mul_le_mul_left (c := (S.q ^ j) ^ card Ix) ?_ (NeZero.pos _)))
  grw [← mul_pow, ← pow_add, ← q, length_le e h' m' r' o lt g' g fin' vol.symm small (Dvd.intro _ q)]

end SteinbergForms.Deform.Member
