import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.ShortVectorForms
import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.RanksAtPlace
import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.BlockRank
import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.MostPrimes
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Level

noncomputable section
namespace RankTwoForms.Points.Knives.Short
open GaussianFoundations Maass Lattices Planes Points.Rows Finset Real Lin.Sub
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {V : L.Div} {k X : ℕ} {g : Fin k → Equiv.Perm Site} {z : Qbar} {s w : Leg} {η t σ ε θ : ℝ}

theorem distAt_sup_le {S} {A A' K K' : L.Sub Unit} (v : PosDiv V) (a : On S A) (a' : On S A') (k : On Sᶜ K) (k' : On Sᶜ K') :
    distAt V (K ⊔ A) (K' ⊔ A') ≤ distAt V K K' + (1 - rk K) * distAt V A A' := by
  have H {S} {X X' Q : L.Sub Unit} (x : On S X) (x' : On S X') (o : On Sᶜ Q) : distAt V (X ⊔ Q) (X' ⊔ Q) = (1 - rk Q) * distAt V X X' := by
    have r {Z : (Red V).Sub Unit} (z : RedOn V S Z) : rk (Z ⊔ red V Q) = rk Q + rk Z * (1 - rk Q) := by
      linarith [(red V).rk_eq Q, rk_sup_add_inf Z (red V Q), show rk (Z ⊓ red V Q) = rk Z * rk Q by simpa using rk_inf_pow_red z o]
    have e {X} (x : On S X) : red V X ⊔ red V Q = red V (X ⊔ Q) :=
      eq_of_le_of_rk_le ((red V).sup_le ..) (by rw [r (On.redOn x), Spec.rk_eq, Spec.rk_eq, (On.indep_compl x o).rk_sup]; linarith)
    have d (A B : (Red V).Sub Unit) : dist A B = 2 * rk (A ⊔ B) - rk A - rk B := by linarith [dist_eq_rk A B, rk_sup_add_inf A B]
    simp only [distAt_eq v, ← e x, ← e x', d, ← sup_sup_distrib_right, r (On.redOn x), r (On.redOn x'), r (Class.sup _ (On.redOn x) (On.redOn x'))]
    ring
  grw [distAt_triangle v _ (K ⊔ A'), H k k' (by simpa), sup_comm K, sup_comm K, H a a' k]
  nlinarith [rk_nonneg A', distAt_nonneg v K K']

theorem Placed.distAt {Y : Rules W} {S} (G : Placed Y g S) (v : PosDiv V) (B s w s' w' z) :
    distAt V (block Y g B s w z) (block Y g B s' w' z) ≤ k * distAt V (Y.val ⟨B, s, w, z⟩) (Y.val ⟨B, s', w', z⟩) := by
  rw [block, block, show (k : ℝ) = #(univ : Finset (Fin k)) by simp]
  induction (univ : Finset (Fin k)) using Finset.cons_induction with
  | empty => simp [distAt_self v]
  | cons a T n h =>
    have o (P) : On (g a '' Y.sites)ᶜ (T.sup fun b => perm (g b) (Y.val P)) :=
      (On _).finsetSup fun b m => On.mono (On.image (Y.on _) _) (G.apart (ne_of_mem_of_not_mem m n)).subset_compl_right
    have o' (P) : On (g a '' Y.sites)ᶜᶜ (perm (g a) (Y.val P)) := by rw [compl_compl]; exact On.image (Y.on _) _
    grw [sup_cons, sup_cons, distAt_sup_le v (o _) (o _) (o' _) (o' _), mul_le_of_le_one_left (distAt_nonneg v ..) (by simp), h]
    simp [add_mul, add_comm, n]

theorem distAt_kernel (Λ : Levels W) {p : RayPrime} (f : IsFarey X z) (l : X ^ 2 < p) (o : 0 < σ) (d : 0 < θ) (a : 0 ≤ ε) (b : ε ≤ 1) :
    distAt (power W p θ) ((Λ.frame σ).kernel Unit 1 z ε) ((Λ.frame (p.1 * σ)).kernel Unit 1 z ε) ≤ 6 * (θ / σ) := by
  obtain ⟨n, u, h, rfl⟩ := f.exists_int (W := W) l
  have v := (modulus_power (W := W) (p := p) d).toPosDiv
  have : Fact (W.infty ⊓ power W p θ = 0) := fact_infty v.nonneg (power_le d.le)
  have h : Powers (W.Integral (power W p θ)) u := fun _ s => AllFields.SizeOn.of_le_smul (c := θ) (h s) v.nonneg (by simp [smul_power])
  have H {l} (le : σ ≤ l) : distAt (power W p θ) ((Λ.frame l).kernel Unit 1 n ε) ((Λ.frame l).kernel Unit 1 (n + (p : ℕ) * u) ε) ≤ 2 * (θ / σ) := by
    have := o.trans_le le
    refine ((Λ.frame l).distAt_kernel_le (θ := θ / l) v (.int n) ((Powers.int n).add ((Powers.nat _).mul h)) a (by positivity) b (by simp) ?_).trans (by gcongr)
    simpa using (Λ.frame l).kills_prime (θ := θ / l) p.rat v (by positivity) (by rw [Λ.scale_width this, div_mul_cancel₀ _ this.ne']; exact power_le d.le) h
  grw [distAt_triangle v _ ((Λ.frame σ).kernel Unit 1 n ε), distAt_comm v, H le_rfl, distAt_triangle v _ ((Λ.frame (p.1 * σ)).kernel Unit 1 n ε),
    H (le_mul_of_one_le_left o.le (one_lt_prime p).le), show distAt _ _ ((Λ.frame (p.1 * σ)).kernel Unit 1 n ε) ≤ _ from Λ.distAt_kernel_le p.rat n o v a d.le b (by simp) (power_le d.le)]
  linarith

theorem sum_weights (t) : ∑ p ∈ primesIn 1 t, log p.1 / p.1 ≤ classDeg * log 4 * exp 1 := sum_primesIn_le 1 t

variable (Y : Coordinate W)

theorem sum_distAt {B l} (z : Problem.Size ⟨B, s, w, 0⟩ l) (le : (w : ℝ) ≤ s) (o : 0 < η) (deep : 1 ≤ η ^ 4 * w * exp t) :
    ∑ p ∈ primesIn 1 t, log p.1 / p.1 * distAt (power W p (η ^ 2 * w)) (Y.val ⟨B, s, w, 0⟩) (Y.val ⟨B, p.leg * s, p.leg * w, 0⟩) ≤
      Y.C * (2 * (classDeg * log 4 * exp 1) + classDeg * l) * η := by
  have C := Y.C_pos
  have m (p) : Modulus W (power W p (η ^ 2 * w)) := modulus_power (by positivity)
  refine (sum_le_sum (g := fun p => log p.1 / p.1 * (2 * Y.C * η) + ddeg (power W p (η ^ 2 * w)) * Y.defect (power W p (η ^ 2 * w)) ⟨B, s, w, 0⟩ * (classDeg * η)) fun p k => ?_).trans ?_
  · have c := Congruent.both' W B p (s := s) (w := w) (sq_nonneg η)
    rw [min_eq_right le] at c
    have e := Y.local_le (m p) c
    rw [Y.ex_scale] at e
    have d := Y.dist_congruent (m p) c
    have n := Y.defect_nonneg (power W p (η ^ 2 * w)) ⟨B, s, w, 0⟩
    generalize distAt _ (Y.val _) _ = x, Y.defect _ ⟨B, s, w, 0⟩ = y at *
    have h : η * x ≤ 2 * Y.C * η ^ 2 + y := by nlinarith [sq_nonneg (x - η), mul_le_mul_of_nonneg_right Y.one_le (sq_nonneg η), sq_nonneg η]
    rw [divisorDegree_power, div_mul_eq_mul_div _ _ y, ← mul_assoc _ (classDeg : ℝ), div_mul_cancel₀ _ (mod_cast classDeg_pos.ne')]
    exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left h (weight_pos p).le, mul_le_mul_of_nonneg_right (weight_le k deep) n]) o
  grw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_weights, Y.sum_defect _ _ z (fun p _ => m p) fun _ _ _ _ => power_inf (by positivity) (by positivity)]
  linarith

variable [Sheaves L] [Places L]

theorem contract (Λ : Levels W) (G : Placed Y.toRules g Λ.sites) (B) {A M M' e : ℝ} (o : 0 < σ) (m : 1 ≤ M) (he : 0 < e) : ∃ C,
    ∀ {w : Leg} {η t ε : ℝ} {X : ℕ} {S : Finset Qbar}, (w : ℝ) ≤ s → 0 < η → η ≤ 1 → 1 ≤ η ^ 4 * w * exp t → 0 < X → X ^ 2 * (w : ℝ) ≤ A → X ^ 2 < exp t →
    (∀ z ∈ S, IsFarey X z) → #S ≤ X ^ 2 → 0 ≤ ε → ε ≤ 1 → #S * ε = M → ε * X ^ 2 ≤ M' → Usually W t (C * η) fun p v =>
      exc ⊤ (zeros (Λ.frame σ).toActs Unit (block Y.toRules g B s w) S ε) ≤ 2 * e + jointRank (testAt (power W p 1) v) w fun z : S =>
        (Λ.frame (p.1 * σ)).kernel Unit 1 z ε ⊔ block Y.toRules g B (p.leg * s) (p.leg * w) z := by
  obtain ⟨C, H⟩ := exists_pair (W := W)
  let l := 4 * s * log (2 + size B * fldRoot (A / s))
  let c := classDeg * log 4 * exp 1
  refine ⟨|classDeg * (σ * (C + 3 * M') + M * (k * (Y.C * l))) / e| + |(c * (6 * A / σ) + M * (k * (Y.C * (2 * c + classDeg * l)))) / e|,
    fun {w η t ε X S} le hη one deep x small large f card a b mass dense => ?_⟩
  have short (z) (m : z ∈ S) : ∃ B', Problem.Size ⟨B', s, w, 0⟩ l ∧ ∀ {s w : Leg}, (w : ℝ) ≤ s → Y.val ⟨B, s, w, z⟩ = Y.val ⟨B', s, w, 0⟩ := by
    obtain ⟨B', h, n⟩ := (f z m).basis B
    have : 0 < A := lt_of_lt_of_le (by positivity) small
    have := size_pos B
    refine ⟨B', Problem.size_short le (h.trans ?_), fun q => (Y.val_eq (n q)).symm⟩
    rw [mul_assoc, ← fldRoot_mul (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (fldRoot_le_fldRoot (by positivity) (by field_simp; exact small)) this.le
  have on (l s w z) : On (Λ.frame l).sitesᶜ (block Y.toRules g B s w z) := Λ.sites_frame l ▸ G.on ..
  have big {p : RayPrime} (m : p ∈ primesIn 1 t) : X ^ 2 < p := mod_cast large.trans_le (exp_le_prime m)
  have θ : 0 < η ^ 2 * w := by positivity
  have sq : η ^ 2 ≤ η := by nlinarith
  obtain ⟨I, Z, i, z, h, loss⟩ := H (Λ.frame σ) x a (by rwa [Λ.scale_width o]) f (mass ▸ m) (on σ s w) (block_mem_class _ _ _ _ _)
  have h : ht I + ht Z ≤ σ * (C + 3 * M') + M * (k * (Y.C * l)) := by
    grw [h, Λ.scale_width o, dense, sum_le_card_nsmul _ _ (k * (Y.C * l)) fun z m => let ⟨_, h, e⟩ := short z m; by grw [ht_block, e le, Y.ht_le h]]
    rw [← mass, nsmul_eq_mul]; linarith
  let E (l s w) (z : S) := (Λ.frame l).kernel Unit 1 z ε ⊔ block Y.toRules g B s w z
  have near : ∑ p ∈ primesIn 1 t, log p.1 / p.1 * distAt (power W p (η ^ 2 * w)) (pi (E σ s w)) (pi (E (p.1 * σ) (p.leg * s) (p.leg * w))) ≤
      (c * (6 * A / σ) + M * (k * (Y.C * (2 * c + classDeg * l)))) * η := by
    have v (p) := (modulus_power (W := W) (p := p) θ).toPosDiv
    simp only [distAt_pi (v _), mul_sum]
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ (c * (6 * (η ^ 2 * w / σ)) + ε * k * (Y.C * (2 * c + classDeg * l) * η)) fun z _ => ?_).trans ?_
    · obtain ⟨B', h, e⟩ := short z z.2
      grw [← sum_distAt Y h le hη deep, ← show _ ≤ c from sum_weights t, sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun p m => ?_
      have := (weight_pos p).le
      grw [distAt_sup_le (v p) (G.on ..) (G.on ..) (by simpa using Λ.on_kernel) (by simpa using Λ.on_kernel), distAt_kernel Λ (f z z.2) (big m) o θ a b,
        Acts.rk_kernel _ (.adm _) a b (by simp), sub_sub_cancel, G.distAt (v p), e le, e (s := p.leg * s) (w := p.leg * w) (by push_cast; exact mul_le_mul_of_nonneg_left le p.leg.pos.le)]
      linarith
    grw [card_univ, Fintype.card_coe, nsmul_eq_mul, sq, ← small, ← mass, ← show (#S : ℝ) ≤ X ^ 2 from mod_cast card]; exact le_of_eq (by ring)
  refine (((Usually.loss (W := W) (θ := η ^ 2 * w) i z (pow_pos hη 2) he (deep.trans_eq (by ring))).mono
    (div_le_div_of_nonneg_right (mul_le_mul sq (mul_le_mul_of_nonneg_left h classDeg.cast_nonneg)
      (mul_nonneg classDeg.cast_nonneg (add_nonneg (ht_nonneg i) (ht_nonneg z))) hη.le) he.le) fun _ _ _ _ => id).and (.dist θ he near)).mono ?_ fun p m v lies ⟨u, u'⟩ => ?_
  · simp only [abs_div, abs_mul, abs_of_pos hη]; exact le_of_eq (by ring)
  let D : Depth W := ⟨p, v, _, lies, θ⟩
  have loss := loss D (big m)
  rw [← jointRank_eq_zeros _ D (on σ s w) (c := fun z : S => z) (nodes_farey f (big m)) (by simp) a b, ← testAt_excess_eq_excess_redAt power_one_nonneg lies θ] at loss
  linarith [jointRank_le_add (power W p 1) v (mul_le_of_le_one_left w.pos.le (sq.trans one)) (E σ s w) (E (p.1 * σ) (p.leg * s) (p.leg * w))]

end RankTwoForms.Points.Knives.Short
