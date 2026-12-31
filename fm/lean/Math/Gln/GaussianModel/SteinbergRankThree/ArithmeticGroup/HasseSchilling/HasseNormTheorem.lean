import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling.ChevalleyCount
import Gln.GaussianModel.Foundations.ArtinReciprocity.Main

noncomputable section
namespace SteinbergRankThree.Hasse
open NumberField Ideal GaussianFoundations.Artin GaussianFoundations.Artin.Cover
open scoped nonZeroDivisors Pointwise IsMulCommutative

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K] [IsCyclic Gal(K/F)]

theorem ncard_le {B : Type} [CommGroup B] {r : ℕ} {ψ : Ideal (𝓞 F) → B} (h : Ray r ψ)
    (norm : ∀ 𝔞 : Ideal (𝓞 K), Away r 𝔞 → ψ (relNorm (𝓞 F) 𝔞) = 1) : (ψ '' {𝔞 | Away r 𝔞}).ncard ≤ Nat.card Gal(K/F) := by
  obtain ⟨s, art, k, frob⟩ := exists_ray_isFrob F K
  have pos := mul_pos h.one_lt.pos k.one_lt.pos
  have h' := h.mono (dvd_mul_right r s) pos
  have k' := k.mono (dvd_mul_left s r) pos
  have ker {𝔞} (w : Away (r * s) 𝔞) (e : art 𝔞 = 1) : ψ 𝔞 = 1 := by
    obtain ⟨q, p, _, a, c⟩ := (k'.prod h').exists_prime w 0
    obtain ⟨b, c⟩ := Prod.mk.inj c
    have := isMaximal_of_prime p
    obtain ⟨Q, _, ⟨rfl⟩⟩ := q.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    obtain ⟨g, k⟩ := exists_frob F Q
    rw [← frob Q g ‹_› (a.dvd (dvd_mul_left ..)) k, b.trans e] at k
    rw [← relNorm_eq_under k] at a c
    rw [← c, norm _ ((away_relNorm.1 a).dvd (dvd_mul_right ..))]
  have (x) (m : x ∈ ψ '' {𝔞 | Away r 𝔞}) : ∃ 𝔞, Away (r * s) 𝔞 ∧ ψ 𝔞 = x := by
    obtain ⟨𝔞, w, rfl⟩ := m
    obtain ⟨𝔮, p, l, _, k⟩ := h.exists_prime w (r * s)
    exact ⟨𝔮, Nat.coprime_of_lt_prime pos.ne' l p, k⟩
  choose! f w e using this
  refine (Set.ncard_le_ncard_of_injOn (art ∘ f) (fun _ _ => Set.mem_univ _) fun x a y b (c : art _ = art _) => ?_).trans (Set.ncard_univ _).le
  obtain ⟨⟨_, 𝔠, v : Away _ 𝔠, rfl⟩, i⟩ := (k'.isUnit ⟨_, _, w y b, rfl⟩).exists_right_inv
  have i : art (f y) * art 𝔠 = 1 := congr($i.1)
  have := ker ((w x a).mul v) (by rw [k'.mul (w x a) v, c, i])
  rw [← ker ((w y b).mul v) (by rw [k'.mul (w y b) v, i]), h'.mul (w x a) v, h'.mul (w y b) v, e x a, e y b] at this
  exact mul_right_cancel this

variable (L : Level F K) {σ : Gal(K/F)}

theorem relIndex_mem (gen : ∀ g, g ∈ Subgroup.zpowers σ) :
    ((L.W ⊓ (dif σ).ker).map ideal ⊔ L.D.map (nrm Gal(K/F))).relIndex (L.D ⊓ (dif σ).ker) ∈ Set.Ioc 0 (Nat.card Gal(K/F)) := by
  set T := (L.W ⊓ (dif σ).ker).map ideal ⊔ L.D.map (nrm Gal(K/F))
  let ψ (𝔞 : Ideal (𝓞 F)) := QuotientGroup.mk' T (frac (𝔞.map (algebraMap _ (𝓞 K))))
  have l := L.one_lt_pow
  have h : Ray (L.r ^ 6) ψ := by
    refine ⟨l, fun a b => by simp only [ψ, Ideal.map_mul, frac_mul (a.map.ne_bot l) (b.map.ne_bot l), map_mul], fun d p => ?_⟩
    obtain ⟨w, m, e⟩ := L.exists_invariant σ d p
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ⟨w, m, by rw [map_span, Set.image_singleton]; exact ideal_eq_frac e⟩)
  have one (𝔞 : Ideal (𝓞 K)) (a : Away L.r 𝔞) : ψ (relNorm (𝓞 F) 𝔞) = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.mem_sup_right ⟨_, ⟨𝔞, ⊤, a, away_top, Units.ext (by simp [coe_frac])⟩, L.nrm_frac a⟩)
  rw [← QuotientGroup.ker_mk' T, Subgroup.relIndex_ker]
  suffices sub : ((L.D ⊓ (dif σ).ker).map (QuotientGroup.mk' T) : Set _) ⊆ ψ '' {𝔞 | Away (L.r ^ 6) 𝔞} from
    ⟨Nat.card_pos_iff.2 ⟨inferInstance, h.finite.subset sub⟩,
      (Set.ncard_le_ncard sub h.finite).trans (ncard_le h fun 𝔞 a => one 𝔞 (a.dvd (dvd_pow_self _ (by decide))))⟩
  rintro _ ⟨I, ⟨⟨𝔞, 𝔟, a, b, e⟩, k⟩, rfl⟩
  obtain ⟨𝔡, f⟩ := dvd_iff_le.2 (map_le_of_le_comap (relNorm_le_comap (𝓞 F) 𝔟))
  have d := (away_mul.1 (f ▸ (away_relNorm.2 b).map)).2
  have l := L.one_lt
  have e : frac (𝔞 * 𝔡) = I * nrm Gal(K/F) (frac 𝔟) := by
    rw [L.nrm_frac b, f, frac_mul (a.ne_bot l) (d.ne_bot l), frac_mul (b.ne_bot l) (d.ne_bot l), ← e, ← mul_assoc, div_mul_cancel]
  obtain ⟨𝔠, c, f⟩ := L.descent (a.mul d) fun g => by rw [e, smul_mul', smul_nrm, smul_eq_self_of_mem_zpowers (gen g) ((dif_eq_one σ).1 k)]
  exact ⟨𝔠, c.pow_right 6, by
    simp only [ψ, f, e, L.nrm_frac b]; exact QuotientGroup.mk_mul_of_mem _ ((QuotientGroup.eq_one_iff _).1 (one 𝔟 b))⟩

theorem exists_norm {t : 𝓞 F} (d : ((L.r ^ 6 : ℕ) : 𝓞 F) ∣ t - 1) (p : Pos (t : F)) {𝔞 : Ideal (𝓞 K)}
    (h : relNorm (𝓞 F) 𝔞 = span {t}) : ∃ x : K, ∏ g : Gal(K/F), g x = algebraMap F K t := by
  obtain ⟨σ, gen⟩ := IsCyclic.exists_generator (α := Gal(K/F))
  have dvd := ambiguous σ ideal_smul L.stable_W L.stable_D L.map_W_le L.relIndex_W (L.hilbert90_W gen) (L.herbrand_units gen)
  obtain ⟨pos, le⟩ := relIndex_mem L gen
  have e1 := le.antisymm (Nat.le_of_dvd pos ((L.card_dvd σ).trans dvd))
  have e2 := Nat.dvd_antisymm (e1 ▸ dvd) (L.card_dvd σ)
  obtain ⟨w, m, e⟩ := L.exists_invariant σ d p
  have a : Away L.r 𝔞 := (away_relNorm (F := F)).1 (h ▸ (away_span d).dvd (dvd_pow_self _ (by decide)))
  have n : ideal w = nrm Gal(K/F) (frac 𝔞) := by rw [L.nrm_frac a, h, map_span, Set.image_singleton]; exact ideal_eq_frac e
  obtain ⟨_, ⟨u, mu, rfl⟩, _, ⟨I, _, rfl⟩, f⟩ := Subgroup.mem_sup.1 <|
    genus σ ideal_smul L.stable_W L.stable_D L.map_W_le L.relIndex_W (L.hilbert90_W gen) (L.herbrand_units gen) (e2.trans e1.symm)
      (x := frac 𝔞) ⟨⟨w, m, n⟩, 𝔞, ⊤, a, away_top, Units.ext (by simp [coe_frac])⟩
  have mv := div_mem m (L.stable_W.nrm_le σ ⟨u, mu, rfl⟩)
  have pw (n : ℕ) : ((⟨1, 0, 1⟩ : Cover K) ^ n).k = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [pow_succ, Cover.mul_def, ih]
  obtain ⟨k, ⟨v, _, ev⟩, _⟩ := exists_zpow (g := ⟨1, 0, 1⟩) (x := w / nrm Gal(K/F) u) (e2.trans_ne Nat.card_pos.ne')
    ⟨⟨⟨one_mem _, by simp⟩, ideal_eq_one.2 ⟨1, by simp⟩⟩, (dif_eq_one σ).2 (by ext <;> simp [Cover.smul_def])⟩
    (fun n ⟨⟨a, _, e⟩, _⟩ => e2.dvd.trans (Int.natCast_dvd_natCast.1 ⟨a.k, by simpa [pw, nrm_def] using congr(($e.symm).k)⟩))
    ⟨⟨mv.1, by simp [n, ← f, map_nrm ideal_smul]⟩, mv.2⟩
  let π : Cover K →* Kˣ := .mk' x fun _ _ => rfl
  have : π (nrm Gal(K/F) (v * u)) = π w := by simp [ev, show π ⟨1, 0, 1⟩ = 1 from rfl]
  rw [nrm_def] at this
  exact ⟨(v * u).x, by simpa [π, nrm_apply, e] using congrArg Units.val this⟩

end SteinbergRankThree.Hasse
