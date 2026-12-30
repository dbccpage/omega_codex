import Gln.GaussianModel.Ramanujan.Laminations.Germs.AssociatedPoints
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FrobeniusPowerBases
import Gln.GaussianModel.Ramanujan.Variety.Smooth.AbsoluteFrobenius

namespace RamanujanBound.Variety

open Filter

variable {k : Type} [CommRing k] {X : Variety k} [X.Projective] (J : Ideal X.A) [X.Homog J]

theorem Mod.exists_pow_smul_toH (M : X.Mod) [Module.Finite X.A M] (g : X.G) :
    ∃ N, ∀ a ∈ X.irr ^ N, ∀ c ∈ (M.H 0).deg g, ∃ m, X.toH M m = a • c := by
  have fg : ((M.cohomologyDegreePart 0 g).map ((X.toH M).range.mkQ.restrictScalars k)).FG := (Module.Finite.iff_fg.1 inferInstance).map _
  obtain ⟨N, e⟩ := exists_pow_smul_eq_bot (X := X) (Submodule.FG.span (A := X.A) fg) fun m _ => X.null_coker_toH M m
  refine ⟨N, fun a ha c hc => (Submodule.Quotient.mk_eq_zero (X.toH M).range).1 (e.le ?_)⟩
  exact Submodule.smul_mem_smul (n := Submodule.Quotient.mk c) ha (Submodule.subset_span ⟨c, hc, rfl⟩)

noncomputable def sectionMod : X.A →ₗ[X.A] X.H 0 (X.O.modIdeal J) := X.toH _ ∘ₗ Submodule.mkQ _

variable {J} in
theorem sectionMod_eq_zero {f : X.A} : sectionMod J f = 0 ↔ ∀ x : X.Point, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val * f ∈ J := by
  simp only [sectionMod, LinearMap.comp_apply, toH_eq_zero, mem_torsion_iff_forms, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero]
  simp

theorem exists_pow_sectionMod (g : X.G) : ∃ N, ∀ a ∈ X.irr ^ N, ∀ c ∈ ((X.O.modIdeal J).H 0).deg g, a • c ∈ (sectionMod J).range := by
  simpa only [sectionMod, LinearMap.range_comp_of_range_eq_top _ (Submodule.range_mkQ _), LinearMap.mem_range] using
    (X.O.modIdeal J).exists_pow_smul_toH g

theorem exists_pow_ker_sectionMod : ∃ N, ∀ a ∈ X.irr ^ N, ∀ f, sectionMod J f = 0 → a * f ∈ J := by
  obtain ⟨N, e⟩ := exists_pow_smul_eq_bot (IsNoetherian.noetherian (X.torsion (X.O.modIdeal J))) le_rfl
  exact ⟨N, fun a ha f h => (Ideal.mul_top J).le ((Submodule.Quotient.mk_eq_zero (J • ⊤ : Submodule X.A X.A)).1
    (e.le (Submodule.smul_mem_smul ha (toH_eq_zero.1 h))))⟩

variable {p : ℕ} [hp : Fact p.Prime] [CharDvd k p] {J} {e : ℕ}

theorem sectionMod_cartier {θ : X.A →+ X.A} (h : ∀ a f, θ (a ^ p ^ e * f) = a * θ f) {f} (z : sectionMod (J.map (X.frobenius p e).ring) f = 0) :
    sectionMod J (θ f) = 0 := by
  have (f) (hf : f ∈ J.map (X.frobenius p e).ring) : ∀ b, θ (f * b) ∈ J := by
    induction hf using Submodule.span_induction with
    | mem _ m => obtain ⟨a, m, rfl⟩ := m; exact fun b => (h a b).symm ▸ J.mul_mem_right _ m
    | zero => simp
    | add _ _ _ _ a b => intro c; rw [add_mul, map_add]; exact add_mem (a c) (b c)
    | smul c f _ a => intro b; convert a (c * b) using 2; rw [smul_eq_mul]; ring
  exact sectionMod_eq_zero.2 fun x => (sectionMod_eq_zero.1 z x).imp fun s m => ⟨m.1, by
    simpa [h] using this _ (Ideal.mem_of_dvd _ (mul_dvd_mul_right (dvd_pow_self _ (pow_ne_zero e hp.out.ne_zero)) f) m.2) 1⟩

theorem sectionMod_pow {f} (z : sectionMod J f = 0) : sectionMod (J.map (X.frobenius p e).ring) (f ^ p ^ e) = 0 :=
  sectionMod_eq_zero.2 fun x => let ⟨s, a, b⟩ := sectionMod_eq_zero.1 z x
    ⟨s ^ p ^ e, mt (x.isPrime.mem_of_pow_mem _) a, by simpa [mul_pow] using Ideal.mem_map_of_mem (X.frobenius p e).ring b⟩

theorem PBasis.smul_mem_range {d : ℕ} (B : X.PBasis p d) {l : X.G} {u : X.A}
    (h : ∀ c ∈ ((X.O.modIdeal J).H 0).deg (l + B.b • B.s.deg), u • c ∈ (sectionMod J).range) {c}
    (hc : c ∈ ((X.O.modIdeal (J.map (X.frobenius p e).ring)).H 0).deg (p ^ e • l)) :
    (u * B.s.val ^ (B.b + d)) ^ p ^ e • c ∈ (sectionMod (J.map (X.frobenius p e).ring)).range := by
  set π := sectionMod (J.map (X.frobenius p e).ring)
  have (x : X.Point) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ f ∈ X.deg (p ^ e • (l + s.deg)), π f = s.val ^ p ^ e • c := by
    obtain ⟨t, i, ht⟩ := x.exists_form
    obtain ⟨n, _, ⟨f, hf, rfl⟩, q⟩ := Mod.exists_mem_deg_toH_eq_pow_smul (s := t ^ p ^ e) (Ideal.le_radical (Ideal.pow_mem_of_mem _ i _ (pow_pos hp.out.pos e))) hc
    refine ⟨t ^ n, mt (x.isPrime.mem_of_pow_mem _) ht, f, ?_, q.trans (by simp [pow_right_comm])⟩
    rwa [smul_add, Form.deg_pow, smul_comm]
  choose s hs f hf q using this
  obtain ⟨θ, hθ, t⟩ : ∃ θ : (Fin d → Fin (p ^ e)) → _, (∀ α, θ α ∈ ((X.O.modIdeal J).H 0).deg (l + B.b • B.s.deg)) ∧
      ∀ α x, (s x).val • θ α = sectionMod J (B.θ α (f x)) := by
    simp only [← forall_and]
    refine Classical.skolem.1 fun α : Fin d → Fin (p ^ e) => (X.O.modIdeal J).exists_glue_forms (s := s) (m := fun x => Submodule.Quotient.mk (B.θ α (f x)))
      (g := l + B.b • B.s.deg) (fun x => ⟨x, hs x⟩) (fun x => ⟨_, add_right_comm l _ _ ▸ B.θ_mem α (hf x), rfl⟩) fun x y => toH_eq_zero.1 ?_
    have := sectionMod_cartier (J := J) (B.θ_mul α) (f := (s x).val ^ p ^ e • f y - (s y).val ^ p ^ e • f x)
      (by rw [map_sub, map_smul, map_smul, q, q, smul_comm, sub_self])
    rwa [map_sub, smul_eq_mul (α := X.A), smul_eq_mul (α := X.A), B.θ_mul, B.θ_mul] at this
  choose r hr using fun α => h _ (hθ α)
  refine ⟨∑ α, r α ^ p ^ e * B.s.monomial B.u α, H_eq_of_forms fun x => ⟨s x ^ p ^ e, mt (x.isPrime.mem_of_pow_mem _) (hs x), ?_⟩⟩
  have z α : π (((s x).val * r α) ^ p ^ e) = π ((u * B.θ α (f x)) ^ p ^ e) := by
    have := sectionMod_pow (J := J) (p := p) (e := e) (f := (s x).val • r α - u • B.θ α (f x))
      (by rw [map_sub, map_smul, map_smul, hr, ← t, smul_comm, sub_self])
    rwa [← frob_apply, map_sub, map_sub, sub_eq_zero] at this
  rw [Form.val_pow, smul_comm, ← q, ← map_smul, ← map_smul, smul_eq_mul (α := X.A), smul_eq_mul (α := X.A), mul_pow, mul_assoc, ← B.sum_θ e (hf x)]
  simp only [Finset.mul_sum, ← mul_assoc, ← mul_pow, map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [mul_comm, ← smul_eq_mul, map_smul, z, ← map_smul, smul_eq_mul (α := X.A), mul_comm]

variable (J p) [FFinite k p] (reg : X.RegularAlong J)
include reg

theorem exists_pow_ker_frobenius : ∃ N, ∀ a ∈ X.irr ^ N, ∀ e f, sectionMod (J.map (X.frobenius p e).ring) f = 0 →
    a ^ p ^ e * f ∈ J.map (X.frobenius p e).ring := by
  let K : Ideal X.A := ⨅ (e) (f) (_ : sectionMod (J.map (X.frobenius p e).ring) f = 0),
    ((J.map (X.frobenius p e).ring).colon {f}).comap (frob X.A p e)
  suffices ∃ N, X.irr ^ N ≤ K from this.imp fun N h a m => by simpa [K] using h m
  refine exists_irr_pow_le fun x => ?_
  simp only [K, Ideal.mem_iInf, Ideal.mem_comap, Submodule.mem_colon_singleton, frob_apply, smul_eq_mul]
  by_cases z : x ∈ X.zeros J
  swap
  · exact (exists_form z).imp fun s h => ⟨h.2, fun e f _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (X.frobenius p e).ring h.1)⟩
  obtain ⟨d, B, hs⟩ := x.exists_coneBasis p (reg x z)
  obtain ⟨N, h⟩ := exists_pow_ker_sectionMod J
  obtain ⟨t, i, ht⟩ := x.exists_form
  refine ⟨t ^ N * B.s, x.isPrime.mul_notMem (mt (x.isPrime.mem_of_pow_mem _) ht) hs, fun e f z => ?_⟩
  rw [Form.val_mul, mul_pow, mul_assoc, ← (B.dual e).sum_θ, Finset.mul_sum]
  refine sum_mem fun α _ => ?_
  rw [← mul_assoc, ← mul_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (X.frobenius p e).ring (h _ (Ideal.pow_mem_pow i N) _ (sectionMod_cartier ((B.dual e).θ_mul α) z)))

theorem exists_pow_range_frobenius (l : X.G) : ∃ N, ∀ g, ∀ᶠ e in atTop, ∀ a ∈ X.irr ^ N,
    ∀ c ∈ ((X.O.modIdeal (J.map (X.frobenius p e).ring)).H 0).deg (p ^ e • l + g),
      a ^ p ^ e • c ∈ (sectionMod (J.map (X.frobenius p e).ring)).range := by
  let K g e : Ideal X.A := ((sectionMod (J.map (X.frobenius p e).ring)).range.colon
    (((X.O.modIdeal (J.map (X.frobenius p e).ring)).H 0).deg (p ^ e • l + g))).comap (frob X.A p e)
  suffices ∀ x ∈ (.univ : Set X.Point), ∃ s : X.Form, s.val ∉ x.ideal ∧ ∀ g, ∀ᶠ e in atTop, s.val ∈ K g e by
    obtain ⟨n, s, h, c⟩ := exists_forms_of_closed isClosed_univ this
    obtain ⟨N, le⟩ := exists_irr_pow_le (J := .span (.range fun i => (s i).val)) fun x =>
      let ⟨i, h⟩ := c x trivial; ⟨_, h, Ideal.subset_span ⟨i, rfl⟩⟩
    exact ⟨N, fun g => (eventually_all.2 fun i => h i g).mono fun e m a ha =>
      Submodule.mem_colon.1 ((Ideal.span_le (I := K g e)).2 (Set.range_subset_iff.2 m) (le ha))⟩
  intro x _
  by_cases z : x ∈ X.zeros J
  swap
  · obtain ⟨s, j, hs⟩ := exists_form z
    refine ⟨s, hs, fun g => .of_forall fun e => Submodule.mem_colon.2 fun c _ => ⟨0, H_eq_of_forms fun y => ?_⟩⟩
    obtain ⟨t, i, ht⟩ := y.exists_form
    obtain ⟨n, m, q⟩ := exists_toH_eq_pow_smul (Ideal.le_radical i) c
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    refine ⟨t ^ n, mt (y.isPrime.mem_of_pow_mem _) ht, ?_⟩
    rw [Form.val_pow, smul_comm, ← q, ← map_smul _ _ (Submodule.Quotient.mk m), ← Submodule.Quotient.mk_smul,
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul (r := frob X.A p e s.val) (Ideal.mem_map_of_mem (X.frobenius p e).ring j)
        Submodule.mem_top)]
    simp
  obtain ⟨d, B, hs, ch⟩ := x.exists_pBasis p (reg x z)
  obtain ⟨N, h⟩ := exists_pow_sectionMod J (l + B.s.deg + B.b • B.s.deg)
  obtain ⟨t, i, ht⟩ := x.exists_form
  have pow {a} (h : a ∉ x.ideal) n : a ^ n ∉ x.ideal := mt (x.isPrime.mem_of_pow_mem n) h
  refine ⟨t ^ N * B.s ^ (B.b + d) * (B.s * B.s), x.isPrime.mul_notMem (x.isPrime.mul_notMem (pow ht _) (pow hs _)) (x.isPrime.mul_notMem hs hs), fun g => ?_⟩
  obtain ⟨n, a, ha, m, dvd⟩ := ch.unit (-g)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).eventually_ge_atTop (n + m)] with e le
  obtain ⟨j, q⟩ := Nat.exists_eq_add_of_le (le_self_add.trans le)
  obtain ⟨b, hb⟩ := mul_dvd_mul (dvd.trans (pow_dvd_pow _ (le_add_self.trans le))) (pow_dvd_pow B.s.val (show j ≤ p ^ e by omega))
  refine Submodule.mem_colon.2 fun c hc => ?_
  convert Submodule.smul_mem _ b (B.smul_mem_range (e := e) (h _ (Ideal.pow_mem_pow i N))
    (Mod.smul_mem' _ (X.mul_mem ha (X.pow_mem B.s.mem j) rfl) hc (by rw [q]; module))) using 1
  simp only [← mul_smul, frob_apply, Form.val_mul, Form.val_pow, mul_pow, hb]
  congr 1; ring

end RamanujanBound.Variety
