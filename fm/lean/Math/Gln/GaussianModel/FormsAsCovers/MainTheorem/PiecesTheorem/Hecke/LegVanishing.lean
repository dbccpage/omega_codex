import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.BranchCutoff

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open Grand Grand.𝔸 FormsAsCovers.Tube FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Hecke FormsAsCovers.Tests.Cusp FormsAsCovers.Tests.Space NumberField Filter Topology Finset
open Grand.Limit (Divisors)
attribute [local instance] Ideal.Quotient.field
variable {n N : ℕ} {P : Type} [Divisors P] {Ω : Set P} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n] {G : Good n N}
  {c : P → Chain n} {τ : P → ℝ → ℝ} {f : Lattices n N → ℝ} {σ : ℝ}

theorem exists_leg (h : IsFibre N c τ (G.S Ω c)) (W : ∀ s, WindowCharts Ω G c τ s) (w : IsSmall f σ) :
    ∃ K ≥ (1 : ℝ), ∀ᶠ T in (space Ω).rich, T.HasAngles (G.S Ω c) → ∀ a χ, T.IsTest (T.LiesOn (G.S Ω c)) a χ →
      ∀ M, T.LiesOn (G.S Ω c ⊓ (G.Z Ω c - K • G.Z' Ω c)) M → (∑ s, G.coeff (G.codim s) • (W s).net.test T f (G.S Ω c) χ) M = 0 := by
  classical
  have := G.v.asIdeal.finiteQuotientOfFreeOfNeBot G.v.ne_bot
  have := Fintype.ofFinite (𝓞 (Fld n) ⧸ G.v.asIdeal)
  let L := {l : Fin (frank n) → 𝓞 (Fld n) ⧸ G.v.asIdeal // l ≠ 0}
  let u (x : L × Subspace n G.v.asIdeal) (i : Bool) := bif i then x.2 ⊔ .span _ {x.1.1} else x.2
  choose R sl using fun x => exists_slight_sum (fun i => h.window (G.windows.linear (u x i))) (fun i => W (u x i))
    (fun i => (bif i then 1 else -1) / absDet (G.windows.u (u x i)) ^ (frank n - 1)) (fun _ => w) fun i => absDet_pos (G.windows.u (u x i))
  obtain ⟨R₀, hR⟩ := Finite.exists_le R
  obtain ⟨t, cv, ag⟩ := G.windows.exists_times G.gen G.eq h.units G.prime G.mem G.good R₀ σ
  obtain ⟨K, pK, ag⟩ := ((eventually_ge_atTop 1).and ag).exists
  have dZ := mem_div (G.flat h.1).1.1; have dZ' := G.div' h.1; have dt (l) := mem_div (Y := space Ω) ⟨_, cv l, rfl⟩
  let E := G.Z Ω c - K • G.Z' Ω c
  have dE : E ∈ (space Ω).Div := by unfold E; divisor
  let F (l : L) : Ω → ℝ := K⁻¹ • G.Z Ω c - ∑ l', (t l ∘ Subtype.val - t l' ∘ Subtype.val) ⊔ 0
  have dF (l) : F l ∈ (space Ω).Div := sub_mem (Submodule.smul_mem _ _ dZ) (sum_mem fun _ _ => sup_div (sub_mem (dt _) (dt _)) (zero_mem _))
  refine ⟨K, pK, ?_⟩
  filter_upwards [eventually_all.2 fun s => (h.window (G.windows.linear s)).isTest (W s) w.weight fun _ => w.spot,
    eventually_cover F (inf_div h.div dE) dF K (fun p _ => by
      have : Nonempty L := ⟨1, fun e => one_ne_zero (congrFun e ⟨0, by linarith [h.two]⟩)⟩
      refine (Finite.exists_min (t · p)).imp fun l m => ?_
      simp [F, m, (one_pos.trans_le pK).ne', -Subtype.forall]),
    eventually_all.2 fun x : {x : L × Subspace n G.v.asIdeal // x.1.1 ∉ x.2} => sl x.1 (V := 0) (C := 0) (d := 1) (zero_mem _) le_rfl (inf_div (inf_div h.div dE) (dF x.1.1))
      (fun i => ((h.window (G.windows.linear (u x i))).under σ).mono fun _ k p s a b c => inf_le_left.trans (inf_le_left.trans (k p s a b c))) fun p s d β y m r => by
      obtain ⟨⟨-, e⟩, d⟩ := (lt_inf_iff.1 d).imp_left lt_inf_iff.1
      rw [zero_mul]
      obtain ⟨C, z, eq⟩ := G.exists_zp_eq_mul_fieldAnomaly G.prime.ne_zero
      have z' : 0 ≤ (c p).fieldMirror.fieldAnomaly G.b := ((lt_max_iff.1 (lt_inf_iff.1 s).2).resolve_right (lt_irrefl _)).le
      refine ag p x.1.1 (h.fixed p) (h.sharp p) ((Chain.fibreWeight_nonneg ..).lt_of_ne' ?_) z' (by rw [← max_eq_left z']; exact sub_pos.1 e) (fun l => ?_) x.1.2 x.2 f β y m (r.trans (hR _))
      · exact eq _ (h.fixed p) (h.sharp p) (lt_inf_iff.1 s).1 ▸ mul_ne_zero (z.2 G.mem) (lt_inf_iff.1 s).1.ne'
      simp only [F, Pi.sub_apply, Finset.sum_apply, sub_pos] at d
      rw [div_eq_inv_mul, ← sub_lt_iff_lt_add']
      exact (le_sup_left.trans (single_le_sum (f := fun l => (t x.1.1 p - t l p) ⊔ 0) (fun _ _ => le_sup_right) (mem_univ l))).trans_lt d]
    with T ts cover sl an a χ hχ
  obtain ⟨b, ts⟩ := exists_isTest_sum univ (G.coeff <| G.codim ·) fun s => ts s a χ hχ
  exact cover _ (ts.additive.mono fun _ m => m.mono fun _ _ => inf_le_left) fun l M m => by
    have on : T.LiesOn (G.S Ω c) M := m.mono fun _ _ => inf_le_left.trans inf_le_left
    obtain ⟨d, m⟩ := m
    rw [Finset.sum_apply]
    refine Tests.Hecke.sum_eq_zero l.2 fun s out => ?_
    obtain ⟨C, -, k⟩ := sl ⟨(l, s), out⟩ (an.keeps .zero le_rfl) a χ hχ d
    replace k := k M on m
    rw [T.kills_zero.1 (by simpa using T.kills_cone (D := 0) ⟨zero_mem _, le_rfl⟩ M), mul_zero, abs_nonpos_iff, Fintype.sum_bool] at k
    change 1 / absDet (G.windows.u (s ⊔ _)) ^ _ * (W (s ⊔ _)).net.test T f _ χ M + -1 / absDet (G.windows.u s) ^ _ * (W s).net.test T f (G.S Ω c) χ M = 0 at k
    have e₁ := G.add_codim s; have e₂ := G.add_codim (s ⊔ .span _ {l.1})
    have q : (G.v.asIdeal.absNorm : ℝ) ≠ 0 := mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm G.v).ne_bot
    have p := (absDet_pos (G.windows.u s)).ne'
    rw [finrank_sup_line out] at e₂
    simp only [Pi.smul_apply]
    dsimp only at k
    generalize (W (s ⊔ .span _ {l.1})).net.test T f (G.S Ω c) χ M = x at k ⊢
    generalize (W s).net.test T f (G.S Ω c) χ M = y at k ⊢
    rw [G.windows.absDet_eq, finrank_sup_line out, pow_succ', mul_div_assoc, ← G.windows.absDet_eq, mul_pow] at k
    have k : x = G.v.asIdeal.absNorm ^ (frank n - 1) * y := by field_simp at k; linarith
    simp only [smul_eq_mul, k, Good.coeff]
    rw [show G.codim s = G.codim (s ⊔ .span _ {l.1}) + 1 by omega, show frank n - 1 = Module.finrank _ s + G.codim (s ⊔ .span _ {l.1}) from
      (Nat.sub_eq_of_eq_add (e₂.symm.trans (add_right_comm ..))), Nat.choose_succ_succ, Nat.choose_one_right,
      show Nat.card (𝓞 (Fld n) ⧸ G.v.asIdeal) = G.v.asIdeal.absNorm from rfl]
    ring

end FormsAsCovers.Summit.Hecke
