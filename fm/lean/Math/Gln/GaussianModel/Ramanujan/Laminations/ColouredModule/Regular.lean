import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.LinearEquations
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LocalSplitting
import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Duality.NegativeTwists

noncomputable section

namespace RamanujanBound.Start

open CategoryTheory Variety GrMod LeafTransversalData Filter Topology Finset

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {g h : X.G} {σ : Type} [Fintype σ] [LinearOrder σ]

theorem good_whole (hh : X.Ample h) : ∀ᶠ n : ℕ in atTop, (whole X).Good (n • h) :=
  (hh.eventually_H_eq_bot (M := X.O) .of_finite 0).mono fun n z => by rw [whole, Mod.good_H]; rwa [zero_add] at z

omit [X.Projective] [Fintype σ] [LinearOrder σ] in
theorem noZero_powers (s : X.System σ) (n : ℕ) : X.NoZero fun j => s.form j ^ n := avoids_univ.1 ((s.avoids _).pow _)

theorem coherent_whole : X.Coherent (whole X) := by rw [whole]; exact Mod.coherent_of_surjOn _ (fun x h => (X.O.isoOn_univ_toH_hom x h).2) .of_finite

variable [PerfectField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] {U : Type} [AddCommGroup U] [Module k U] {δ : X.G}
  {D : ℕ → LenCat k} {R : ℕ → Type} [∀ e, Ring (R e)] [∀ e, Algebra k (R e)] [X.Integral] (S : Seed p X U δ D R)

namespace Seed

theorem koszulExact {Z : ℕ → Type} [∀ e, AddCommGroup (Z e)] [∀ e, Module k (Z e)] [∀ e, Module.Finite k (Z e)]
    (small : Tendsto (fun e => (Module.finrank k (Z e) : ℝ) / (p ^ e : ℕ) ^ X.dim) atTop (𝓝 0)) {s : σ → X.Form} {i : ℕ}
    (H : ∀ᶠ e in atTop, ∃ z : (Finset σ → whole X) →ₗ[k] Z e, ∀ c, (whole X).Cochain (fun j => s j ^ p ^ e) i (p ^ e • g) c →
      Koszul.d (fun j => (s j ^ p ^ e).val) c = 0 → z c = 0 → ∃ b, Koszul.d (fun j => (s j ^ p ^ e).val) b = c) : S.sheaf.el.KoszulExact s i g := by
  let q (T : Finset σ) := g + ∑ j ∈ T, (s j).deg
  have mem T V : Koszul.coef (fun j => (s j).val) V T ∈ X.deg (q V - q T) := sum_mem fun j m => by
    split_ifs with e
    · exact zsmul_mem (by simpa [q, ← e, sum_erase_eq_sub m] using (s j).mem) _
    · exact zero_mem _
  have pow e T V : Koszul.coef (fun j => (s j).val) V T ^ p ^ e = Koszul.coef (fun j => (s j ^ p ^ e).val) V T := by
    simp only [← frob_apply X.A p e, Koszul.coef, map_sum, apply_ite, map_zsmul, map_zero]; rfl
  refine (Mod.koszulExact_iff_solves ..).2 (S.rooted.some.solves small (d := q) (r := Sum.elim q fun T : {T : Finset σ // #T ≠ i} => q T)
    mem ?_ (H.mono fun e ⟨z, H⟩ => ⟨z, fun m hm E l => ?_⟩))
  · rintro T (V | V)
    · exact mem ..
    · dsimp only [Sum.elim_inr]; split_ifs <;> simp [X.one_mem, q, *]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, pow, ← Koszul.d_eq_sum] at E ⊢
  refine (H m ⟨fun T => ?_, fun T ne => ?_⟩ (funext E.1) l).imp fun _ => congrFun
  · simpa only [q, Form.deg_pow, smul_add, smul_sum, add_zero] using hm T
  · simpa [zero_pow (pow_ne_zero e hp.out.ne_zero)] using E.2 ⟨T, ne⟩

omit [PerfectField k] [CharP k p] [X.Integral] [LinearOrder σ] in
theorem good_powers (s : σ → X.Form) (g : X.G) : ∀ᶠ e in atTop, ∀ T : Finset σ, X.Ample (g + ∑ j ∈ T, (s j).deg) →
    (whole X).Good (p ^ e • g + ∑ j ∈ T, (s j ^ p ^ e).deg) := eventually_all.2 fun T => eventually_imp_distrib_left.2 fun h => by
  simpa only [Form.deg_pow, smul_add, smul_sum] using (tendsto_pow p).eventually (good_whole h)

theorem good (hg : X.Ample g) : S.sheaf.el.Good g := by
  obtain ⟨h, hh, gen⟩ := X.exists_polarises_generated
  obtain ⟨n, s, rfl⟩ := gen.system
  refine ((Mod.regular_iff s hh).2 fun m i => S.koszulExact (Z := fun _ => Fin 0 → k) (by simp) ?_).good
  exact (good_powers s.form _).mono fun e H => ⟨0, fun c a b _ => Mod.koszulExact_of_good (noZero_powers s _)
    (fun T _ => H T ((hg.add_generated (gen.nsmul m)).add_generated (.sum fun _ _ => gen))) c a b⟩

omit [X.Projective] [X.Integral] [PerfectField k] in
theorem large_ample : ∀ᶠ g in X.large, X.Ample g := eventually_large.2 fun _ hh => hh.ample.eventually

instance : S.sheaf.IsRegular := ⟨large_ample.mono fun _ => S.good⟩

theorem H_eq_bot (hh : X.Ample h) {i : ℕ} (l : i < X.dim) : (S.sheaf.el.H i).deg (-h) = ⊥ := by
  obtain ⟨n, s, -, a⟩ := exists_system_large large_ample (-h)
  replace a (T : Finset (Fin n)) (ne : T.Nonempty) : X.Ample (-h + ∑ j ∈ T, (s.form j).deg) := by simpa using a _ ne.card_ne_zero
  have small {M : X.Mod} (c : X.Coherent M) : Tendsto (fun e => (M.h i (p ^ e • -h) : ℝ) / (p ^ e : ℕ) ^ X.dim) atTop (𝓝 0) := by
    obtain ⟨c, b⟩ := c.exists_h_sub_le hh i 0
    refine (tendsto_div_pow (f := fun n => M.h i (n • -h)) (.of_bound (c * 2 ^ i) ((eventually_ge_atTop 1).mono fun n l => ?_)) l).comp (tendsto_pow p)
    have := (b n).trans (show _ ≤ c * (2 * n) ^ i by gcongr; omega)
    simpa [mul_pow, mul_assoc] using (Nat.cast_le (α := ℝ)).2 this
  have (e : ℕ) := (coherent_whole (X := X)).finite_H i (p ^ e • -h)
  have ex := S.koszulExact (Z := fun e => ((whole X).H i).deg (p ^ e • -h)) (small coherent_whole) <| (good_powers s.form (-h)).mono fun e H =>
    Mod.exists_koszulClass (noZero_powers s _) (fun T ne => H T (a T ne)) i
  obtain _ | i := i
  swap; exact (Mod.H_succ_eq_bot_iff (s := s.form) s.irr_le fun T ne => S.good (a T ne)).2 ex
  have zero : Limits.IsZero (S.sheaf.obj (-h)) := Ultra.isZero_iff.2 <|
    (zero_mul S.size ▸ ((small (M := X.O) .of_finite).mono_left Nat.hyperfilter_le_atTop).mul_const S.size).congr fun e =>
      ((S.len_level e 0 (-h)).trans (by rw [add_zero])).symm
  refine (Mod.H_zero_eq_bot_iff (s := s.form) s.irr_le fun T ne => S.good (a T ne)).2 fun c hc z => funext fun T => ?_
  obtain ⟨j, rfl⟩ | ne := (eq_or_ne #T 1).imp_left card_eq_one.1
  swap; exact hc.zero T ne
  obtain ⟨b, rfl⟩ := ex c hc z
  obtain ⟨w, e⟩ := (GrMod.mem_deg ..).1 (S.sheaf.el.proj_mem (-h) (b ∅))
  rw [(ModuleCat.subsingleton_of_isZero ((FreydMitchellEmbedding _).map_isZero zero)).elim w 0, map_zero] at e
  rw [← S.sheaf.el.proj_of_mem (hc.mem {j}), Koszul.d_apply, sum_singleton, sum_singleton, erase_singleton, map_zsmul, add_comm,
    S.sheaf.el.proj_add_smul (s.form j).mem, ← e, smul_zero, smul_zero]; rfl

theorem deep (hh : X.Ample h) : S.sheaf.el.Deep X.dim h (-h) := fun i l n => by
  convert S.H_eq_bot (hh.nsmul n.succ_ne_zero) l using 2; rw [succ_nsmul]; abel

theorem flatOn {I : Ideal X.A} (sm : X.SmoothAlong I) : X.FlatOn (X.zeros I) S.sheaf.el :=
  let ⟨_, hh, gen⟩ := X.exists_polarises_generated
  (S.deep hh.ample).flatOn hh (X.isClosed_zeros I) sm.regular fun n => S.good (hh.ample.add_generated (gen.nsmul n))

end Seed

end RamanujanBound.Start
