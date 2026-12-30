import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Sections.Index
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.MatrixInequalities
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.LoomisWhitney.Main

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Sections

variable {F E : Lin} [Tensor F] [Complete F] [Tensor E] [ValuedField E] {V : Hodge.Variety F} {B : Fibre V.const} {N A : F.Sub Unit}
  {I K : B.κ.Sub Unit} {θ d ε : ℝ}

theorem level_stable (W : Whole V) {e : Maass.PPoint V.const E} {R M} (c : Set.Countable R) (p : 0 < ε) (y : (latticeSystemMk N A M).Good e)
    (n : On Rᶜ N) (a : On Rᶜ A) (m : Lies Rᶜ M) : ∀ᶠ l : ℕ in atTop, ∀ X Y : LatticeSystem F E, Y.Good e → X = Y * latticeSystemMk N A M ^ l →
      ∀ᶠ p in level e, ∀ s : Space e R p.2 (p.1 * X), s.matrixValuedPoint₂.Stable ε N (N ⊓ A) M := by
  obtain ⟨l, δ, d, h⟩ := LatticeSystem.exists_stable (ε := ε / 6) y (W.slow y.over) (by positivity)
  filter_upwards [eventually_ge_atTop l] with l' le X Y g q
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' le
  have x := (q ▸ g.mul (y.pow _) : X.Good e).over
  filter_upwards [level_good, level_mul x d, level_mul (x.mul y.over) d, level_mul (δ := 1 / 6) x (by norm_num)] with r ⟨o, u⟩ h₁ h₂ h₃ s
  have := h _ (o.mul (g.mul (y.pow i))) _ u (by simpa [q, pow_add, mul_assoc] using h₁) (by simpa [q, pow_add, mul_assoc] using h₂)
  convert s.stable (ε := ε / 6) (δ := 1 / 6) c (by norm_num) (by rwa [map_mul]) (by positivity) (by simpa [q, pow_add, mul_assoc] using this) n a m
    ((LatticeSystem.good_iff.1 y).2.1.trans inf_le_right).within
  ring

theorem step (W : Whole V) (j : SitedFieldEmbedding B.κ E) (t : ∀ {ι : Type} [Finite ι] (X Y : B.κ.Sub ι), red (j (X ⊔ Y)) = red (j X) ⊔ red (j Y))
    (x : V.Finite (sys N A)) (i : I ≤ K) (k : K ≤ B.c N) (p : 0 < θ) (d0 : 0 ≤ d) (e : 0 < ε)
    (h : ∀ w : B.Arc, w.potential θ N A I ≤ w.potential θ N A K + d) :
    ∃ (Z : Sys F) (l : ℕ) (𝒴 : Finset (Sys F)), ∃ δ > 0, V.Finite Z ∧ (∀ Y ∈ 𝒴, Y.Over V.const ⊤) ∧
      ∀ X : LatticeSystem F E, X.Good (B.c.push j) → ∀ u > 0, (∀ Y ∈ 𝒴, IsLevel V.const u δ (X.toSys * Y)) →
        ∀ S N' A' M, On S N → On S A → On S I → On S K → On Sᶜ N' → On Sᶜ A' → Lies Sᶜ M →
          latticeSystemMk N' A' M = X * .plain (B.c.push j) Z * latticeSystemMk N A (cutLat θ (j (B.c N)) (j I)) ^ l * latticeSystemMk N A (cutLat θ (j (B.c N)) (j K)) ^ l →
            ∃ R, V.const R ∧ R ≤ N' ⊓ N ∧ exc R (A' ⊔ A) ≤ ε * (exc N' A' * exc N A) ∧
              len (M * cutLat θ (j (B.c N)) (j K)) (M * cutLat θ (j (B.c N)) (j I) ⊔ sub (j (B.c R))) ≤
                θ * (d + ε) * u * (exc N' A' * exc N A) := by
  classical
  obtain ⟨n, -, r⟩ := Sys.over_sys.1 x.over
  have ov {X} (x : V.Finite X) : X.Over V.const ⊤ := W.top ▸ x.over
  obtain ⟨R, c, inf, oN, oA, oI, oK⟩ : ∃ R : Set Site, R.Countable ∧ R.Infinite ∧ On Rᶜ N ∧ On Rᶜ A ∧ On Rᶜ I ∧ On Rᶜ K := by
    obtain ⟨S, s, _, _, _, _⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and ((eventually_on I).and (eventually_on K))))
    obtain ⟨R, l, c, i⟩ := Set.Infinite.exists_subset_countable_infinite (s := Sᶜ) fun f => Set.not_countable_univ (by simpa using s.union f.countable)
    exact ⟨R, c, i, by sites, by sites, by sites, by sites⟩
  have fin : V.Finite (sys N (N ⊓ A)) := x.of_covers (by simp [W.top, n, r]) fun M m Λ l => by
    simp [Sys.hull_eq_div, Sys.unnormalizedHull_mul_congr (A := N ⊓ A) (A' := A) n m.1 l (by simp)]
  obtain ⟨𝒜, 𝒮, η, η0, o𝒜, o𝒮, tests⟩ := exists_excMod_sub_le (d := d) W j t fin inf_le_left i k p (half_pos e) (by simpa [Arc.potential] using h) c inf oN
    (by sites) oI oK
  have lies {I} (o : On Rᶜ I) : Lies Rᶜ (cutLat θ (j (B.c N)) (j I)) := by have := j.on o; have := j.on (B.c.on n oN); unfold cutLat; sites
  have good {I} (l : I ≤ B.c N) : (latticeSystemMk N A (cutLat θ (j (B.c N)) (j I))).Good (B.c.push j) :=
    LatticeSystem.good_iff.2 ⟨ov x, Sections.cutLat_le p (j.mono l), θ, le_sup_right⟩
  obtain ⟨l, sI, sK⟩ := ((level_stable W c η0 (good (i.trans k)) oN oA (lies oI)).and (level_stable W c η0 (good k) oN oA (lies oK))).exists
  have plain (Y : F.Sub Unit) : LatticeSystem.plain (B.c.push j) (sys ⊤ Y) = latticeSystemMk ⊤ Y (ball 0) := by simp [LatticeSystem.plain_sys _ V.const.top]
  obtain ⟨m, sZ⟩ := (𝒮.eventually_all.2 fun Y y =>
    level_stable W c η0 (plain Y ▸ LatticeSystem.good_plain (ov (o𝒮 Y y).2)) (Class.top _) (o𝒮 Y y).1 (lies_ball ..)).exists
  have z {s} (l : s ⊆ 𝒮) : V.Finite (∏ Y ∈ s, sys ⊤ Y ^ m) := .prod fun Y y => (o𝒮 Y (l y)).2.pow m
  have gZ := LatticeSystem.good_plain (e := B.c.push j) (ov (z le_rfl)); have gI := (good (i.trans k)).pow l; have gK := (good k).pow l
  have g := (gZ.mul (gI.mul gK)).over
  generalize eX : LatticeSystem.plain (B.c.push j) _ * _ = X at g
  replace sZ Y (y : Y ∈ 𝒮) := sZ Y y X _ ((LatticeSystem.good_plain (ov (z (𝒮.erase_subset Y)))).mul (gI.mul gK)) (by
    have o := ov (o𝒮 Y y).2
    have pow (m : ℕ) : LatticeSystem.plain (B.c.push j) (sys ⊤ Y ^ m) = latticeSystemMk ⊤ Y (ball 0) ^ m := by
      induction m with
      | zero => simp
      | succ m h => rw [pow_succ, LatticeSystem.plain_mul _ (o.pow m) o, h, plain, pow_succ]
    rw [← eX, ← 𝒮.prod_erase_mul _ y, LatticeSystem.plain_mul _ (ov (z (𝒮.erase_subset Y))) (o.pow m), pow, mul_right_comm])
  obtain ⟨δ, δ0, small⟩ := (Eventually.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 6 by norm_num)) (nhdsWithin_le_nhds (ContinuousAt.eventually_lt
    (f := fun δ : ℝ => δ * (3 * (d + ε) + 6)) (g := fun _ => ε / 4) (by fun_prop) (by fun_prop) (by simpa)))).exists
  refine ⟨_, l, (level_exists ?_).imp fun _ => .imp fun _ => .imp_right (.intro (z le_rfl))⟩
  have r0 : 0 < ε * exc N A / 8 := by positivity
  filter_upwards [level_good, level_mul g δ0.1, level_mul (g.mul (ov fin)) δ0.1, 𝒜.eventually_all.2 fun Y y => level_rk V.packings c g (o𝒜 Y y) η0,
    𝒮.eventually_all.2 sZ, sI X _ (gZ.mul gK) (by rw [← eX, mul_right_comm, mul_assoc]), sK X _ (gZ.mul gI) (by rw [← eX, mul_assoc]),
    level_rk V.packings c g oN r0, level_rk V.packings c g (Class.inf _ oN oA) r0] with q ⟨o, u⟩ lv lv' h𝒜 h𝒮 hI hK hN hA S N' A' M n₁ a₁ i₁ k₁ n' a' m' eq
  rw [← map_mul] at lv; rw [← mul_assoc, ← map_mul] at lv'; rw [mul_assoc, mul_assoc, eX] at eq
  obtain ⟨s⟩ := nonempty_space inf (o.mul (eX ▸ gZ.mul (gI.mul gK))) u δ0 lv
  obtain ⟨J, mem, le, sh, bound⟩ := s.index (D := d + ε / 2) δ0 lv lv' n inf_le_left (j.mono i) (j.mono k) oN (by sites) (j.on oI) (j.on oK) p
    (by positivity) (hN s) (hA s) (tests _ (h𝒜 · · s) (fun Y y => by simpa using h𝒮 Y y s) (hI s) (hK s))
  obtain ⟨f, eN, eA, eI, eK, rfl, rfl, rfl⟩ : ∃ f, perm f N = N ∧ perm f A = A ∧ perm f I = I ∧ perm f K = K ∧
      perm f s.N = N' ∧ perm f s.A = A' ∧ move f s.M = M := by
    obtain ⟨g, rfl, rfl, rfl⟩ := latticeSystemMk_eq_iff.1 (s.eq.trans eq.symm)
    obtain ⟨U, cU, _, _, _, _⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and ((eventually_on I).and (eventually_on K))))
    obtain ⟨f, q, q'⟩ := Site.exists_glue₂ (S := U ∩ (Rᶜ ∩ S)) (T := R ∩ g ⁻¹' Sᶜ) (cU.mono Set.inter_subset_left) (c.mono Set.inter_subset_left) 1 g
      (by clear * -; grind) (by clear * -; simp only [Equiv.Perm.coe_one, Set.image_id]; grind)
    refine ⟨f, ?_, ?_, ?_, ?_, On.congr (On.inter s.sites_R.1 (on_perm.1 n')) q', On.congr (On.inter s.sites_R.2.1 (on_perm.1 a')) q',
      Lies.congr (Lies.inter s.sites_R.2.2 (lies_move.1 m')) q'⟩ <;> exact On.fixed (On.inter ‹_› (On.inter ‹_› ‹_›)) q
  rw [Hulls.excess_self_inf₃] at sh bound
  have := exc_nonneg s.N s.A; have := δ0.1
  refine ⟨perm f J, V.const.perm_mem f mem, by simpa [eN] using (perm f).mono le, ?_, ?_⟩
  · conv_lhs => rw [← eA, ← Hom.map_sup, Emb.excess_hom_eq]
    grw [show exc J (s.A ⊔ A) ≤ exc J (s.A ⊔ N ⊓ A) by gcongr; simp, sh, Emb.excess_hom_eq]
    gcongr; nlinarith [mul_nonneg this.le d0, mul_pos this e]
  rw [← len_move f] at bound
  refine le_trans (le_of_eq ?_) (bound.trans ?_)
  · have eN' : perm f (B.c N) = B.c N := by rw [← B.c.map_perm f n, eN]
    have push (Y : F.Sub Unit) : B.c.push j Y = j (B.c Y) := rfl
    rw [B.c.map_perm f mem]
    conv_lhs => rw [← eI, ← eK, ← eN']
    simp [cutLat, push]
  rw [Emb.excess_hom_eq, show θ * (d + ε) * q.2 * (exc s.N s.A * exc N A) = θ * ((d + ε) * exc N A) * (q.2 * exc s.N s.A) by ring]
  gcongr; nlinarith [mul_pos (mul_pos this e) r]

end SteinbergRankThree.Gauss.Fibre
