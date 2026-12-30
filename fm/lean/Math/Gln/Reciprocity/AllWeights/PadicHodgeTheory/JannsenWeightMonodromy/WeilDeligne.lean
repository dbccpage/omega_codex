import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.WeilGroupComparison
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.FontaineOperators
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.FrobeniusPowers
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces

set_option maxHeartbeats 200000

noncomputable section

open NumberField Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {p r : ℕ} [Fact p.Prime] {x : WeilDeligneTheory.Pt} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl p}

theorem exists_wd (along : PadicHodge.Ind e x.P) {L : PadicHodge.LRep p r} {D N} (h : PadicHodge.IsWeilDeligneRepOf ((CharactersWithLocalConditions.Gal x.k).comap (PadicHodge.res e)) L D N) :
    ∃ V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl p) r, V.N = N ∧ (∀ (g : PadicHodge.Γ p) (m : PadicHodge.res e g ∈ x.W), V.ρ ⟨_, m⟩ = D g) ∧
      PadicHodge.IsWeilDeligneRepOf ((CharactersWithLocalConditions.Gal x.k).comap (PadicHodge.res e)) L (fun g => WeilDeligneTheory.subgroupExtendByZero₃ (fun w => V.ρ w) (PadicHodge.res e g)) V.N := by
  obtain ⟨f, -, hq, into, onto⟩ := exists_weil along
  choose s a b hs dg using fun w : x.W => onto w w.2
  have inj := ((PadicHodge.trans p).inj e).1
  have mem (w : x.W) : s w ∈ (CharactersWithLocalConditions.Gal x.k).comap (PadicHodge.res e) := by
    rw [Subgroup.mem_comap, hs]
    exact ((WeilDeligneTheory.weil.le x).2 w.2).2
  obtain ⟨U, hU, triv⟩ := wd_smooth h
  have one : s 1 = 1 := inj ((hs 1).trans (map_one _).symm)
  have mul (u v : x.W) : s (u * v) = s u * s v := inj (by rw [hs, map_mul, hs, hs]; rfl)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : x.W →* WeilDeligneTheory.Mat r (PadicAlgCl p), ∀ w, ρ w = D (s w) :=
    ⟨⟨⟨fun w => D (s w), (congrArg D one).trans (triv 1 U.one_mem deg_one)⟩,
      fun u v => (congrArg D (mul u v)).trans (wd_mul h (mem u) (mem v) (dg u) (dg v))⟩, fun _ => rfl⟩
  have ne : (p : PadicAlgCl p) ≠ 0 := NeZero.ne _
  have rel (w : x.W) : ρ w * N = (x.q : PadicAlgCl p) ^ WeilDeligneTheory.deg x.k x.P w • (N * ρ w) := by
    have deg := (into _ _ _ (mem w) (dg w)).2
    rw [hs] at deg
    rw [hρ, hq, Nat.cast_pow, ← _root_.zpow_natCast, ← _root_.zpow_mul, deg, zpow_sub₀ ne, _root_.zpow_natCast, _root_.zpow_natCast,
      div_eq_inv_mul, mul_smul, ← wd_rel h (mem w) (dg w), inv_smul_smul₀ (pow_ne_zero _ ne)]
  obtain ⟨phi, degPhi, lt, -⟩ := WeilDeligneTheory.weil.phi x
  have nil : IsNilpotent N := isNilpotent_of_rel ((Group.isUnit (⟨_, phi⟩ : x.W)).map ρ) lt (by
    rw [rel, degPhi, _root_.zpow_neg_one, smul_inv_smul₀ (Nat.cast_ne_zero.2 (zero_lt_one.trans lt).ne')])
  obtain ⟨k', -, fd, le⟩ := ((PadicHodge.trans p).op x.P e x.k along x.fd).2.2 U hU
  have smooth : WeilDeligneTheory.Smooth ρ := ⟨k', fd, fun g hI hG => by
    refine (hρ g).trans (triv _ (le ?_) (((PadicHodge.trans p).ine x.P e _ along).1 ?_))
    · rwa [((PadicHodge.trans p).op x.P e k' along fd).2.1, Subgroup.mem_comap, hs]
    · rw [hs]
      exact hI.1⟩
  have val (g : PadicHodge.Γ p) (m : PadicHodge.res e g ∈ x.W) : ρ ⟨_, m⟩ = D g := (hρ _).trans (congrArg D (inj (hs ⟨_, m⟩)))
  exact ⟨⟨ρ, N, smooth, nil, rel⟩, rfl, val,
    wd_congr h fun g hg a b d => ((WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (into g a b hg d).1).trans (val g _)).symm⟩

theorem isPure_of_deg {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl p) r} {w : ℕ} (h : ReciprocityAllWeights.WeightMonodromy₂.IsPureWeilDeligne V w) (Φ : x.W) {n : ℕ} (pos : 0 < n)
    (deg : WeilDeligneTheory.deg x.k x.P Φ = -n) : ReciprocityAllWeights.WeightMonodromy₂.IsPure (V.ρ Φ) V.N (x.q ^ n) w := by
  obtain ⟨m, hm, -, same⟩ := WeilDeligneTheory.P.central V.smooth
  obtain ⟨phi, degPhi, lt, norm⟩ := WeilDeligneTheory.weil.phi x
  have q := zero_lt_one.trans lt
  have eq := same Φ (⟨_, phi⟩ ^ n) (by
    rw [deg, SubmonoidClass.coe_pow, ← _root_.zpow_natCast, WeilDeligneTheory.weil_deg_zpow₃ WeilDeligneTheory.weil x phi, degPhi, mul_neg_one])
  rw [← isPure_pow_iff _ _ (pow_pos q n) hm, ← map_pow, eq, map_pow, isPure_pow_iff _ _ (pow_pos q n) hm, map_pow,
    isPure_pow_iff _ _ q pos.ne', norm]
  exact h _ degPhi

theorem isPure_of_wd (along : PadicHodge.Ind e x.P) {L : PadicHodge.LRep p r} {w : ℕ}
    (pure : ∀ V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl p) r, PadicHodge.IsWeilDeligneRepOf ((CharactersWithLocalConditions.Gal x.k).comap (PadicHodge.res e)) L
      (fun g => WeilDeligneTheory.subgroupExtendByZero₃ (fun w => V.ρ w) (PadicHodge.res e g)) V.N → ReciprocityAllWeights.WeightMonodromy₂.IsPureWeilDeligne V w)
    {D N} (h : PadicHodge.IsWeilDeligneRepOf ((CharactersWithLocalConditions.Gal x.k).comap (PadicHodge.res e)) L D N) {Φ : PadicHodge.Γ p} (mem : PadicHodge.res e Φ ∈ CharactersWithLocalConditions.Gal x.k) {j : ℕ} (pos : 0 < j)
    (deg : PadicHodge.Deg Φ 0 j) : N * D Φ = (p : PadicAlgCl p) ^ j • (D Φ * N) ∧ ReciprocityAllWeights.WeightMonodromy₂.IsPure (D Φ) N (p ^ j) w := by
  refine ⟨by rw [wd_rel h mem deg, pow_zero, one_smul], ?_⟩
  obtain ⟨V, rfl, val, hV⟩ := exists_wd along h
  obtain ⟨f, hf, hq, into, -⟩ := exists_weil along
  obtain ⟨m, eq⟩ := into Φ 0 j mem deg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, WeilDeligneTheory.deg x.k x.P (PadicHodge.res e Φ) = -n :=
    Int.exists_eq_neg_ofNat (nonpos_of_mul_nonpos_right (eq.trans_le (by omega)) (Int.natCast_pos.2 hf))
  obtain rfl : j = f * n := by
    rw [hn, mul_neg, ← Nat.cast_mul] at eq
    omega
  rw [← val Φ m, pow_mul, ← hq]
  exact isPure_of_deg (pure V hV) ⟨_, m⟩ (Nat.pos_of_mul_pos_left pos) hn

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
