import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.VarianceMaximisation
import Gln.GaussianModel.Foundations.ChargedBits.OptimalDegree

noncomputable section
namespace Maass.HardSubspace₂.Condition.ApproximationWithSubspaces
open GaussianFoundations GaussianFoundations.TestsBoundedBy Lin.Sub Equiv Filter Topology
variable {Γ : Task}

theorem exists_limit {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (B : I → ApproximationWithSubspaces Γ) (err : Tendsto B 𝒰 sharp)
    (low : ∀ j, ∃ c, ∀ᶠ i in 𝒰, c ≤ score j (B i)) : ∃ ω : ApproximationWithSubspaces Γ, ω.IsExact ∧ ∀ j c, (∀ᶠ i in 𝒰, c ≤ score j (B i)) → c ≤ score j ω := by
  let P := Families.supported fun i => (B i).L
  obtain ⟨K, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 P
  obtain ⟨_, ex, H⟩ := exists_best Λ Families.closed_supported fun _ p => err (eventually_err p)
  obtain ⟨F, lim⟩ := Flags.exists_limit Λ fun i => (B i).F
  have steps s u : Bd (F.y s u) ∧ 0 ≤ dg (fun _ => 0) (F.y s u) := (lim s).isIn (Exact.closed 0) (fun u =>
    have k c (l : c < 0) := H.le (D := fun _ => 0) ((lim s).mem u) (fun i => (B i).bd_y s u) (tendsto_const_nhds (x := c))
      ((err.eventually (eventually_sharp s u (neg_pos.2 l))).mono fun _ h => neg_neg c ▸ h.2)
    ⟨(k _ neg_one_lt_zero).1, le_of_forall_lt_imp_le_of_dense fun c l => (k c l).2⟩) u
  have pg a : P fun i => (B i).graph a := let ⟨I, h⟩ := Γ.exists_on a; ⟨I, I.countable_toSet, fun i => (B i).on_graph h⟩
  have pt {n} (t : Term Γ n) : P fun i => (B i).val t := ⟨_, t.countable, fun i => (B i).on_val t⟩
  have px (r : Name Γ) : P fun i => (B i).X r := pt r.term
  have sym {ι : Type} [Finite ι] g D {X : K.Sub ι} (h : Bd X) : Bd (perm g X) ∧ dg D X ≤ dg D (perm g X) := by
    obtain ⟨X, m, b, rfl, t⟩ := H.best h
    rw [← Λ.lim_perm g m]
    exact H.le (P.perm_mem g m) (fun i => bd_perm g (b i)) (t D) (.of_forall fun i => (degreePerm g D (b i)).ge)
  have : Symmetric K := ⟨fun g _ h => (sym g 0 h).1, fun g D _ h => le_antisymm (by simpa using (sym g⁻¹ D (sym g D h).1).2) (sym g D h).2⟩
  have sends {ι : Type} [Finite ι] {G} {X Y : ∀ i, (B i).L.Sub ι} (g : P G) (x : P X) (y : P Y) (h : ∀ i, Sends (G i) (X i) (Y i)) :
      Sends (Λ.lim G) (Λ.lim X) (Λ.lim Y) := by
    have := Λ.lim_mono (P.inf (P.left g) (P.comap x)) (P.comap y) (.of_forall h)
    rwa [Λ.lim_inf (P.left g) (P.comap x), Λ.lim_left g, Λ.lim_comap _ x, Λ.lim_comap _ y] at this
  have rep := IsRep.lim Λ (fun i => (B i).rep) pg
  let A : Approx Γ.toRules :=
    { L := K
      graph a := Λ.lim fun i => (B i).graph a
      rep
      bd_graph a := (rep.isGraph a).of_ends <| (Subring.closure_le (s := {a | ∃ D, Γ.mor a D}) (t := (ends Bd).comap rep.op)).2 (fun a ⟨D, h⟩ => ⟨_, rep.isGraph a,
        (H.le (pg a) (fun i => (B i).bd_graph a) tendsto_const_nhds (.of_forall fun i => (B i).good.mor h)).1⟩) (Γ.mem_closure a)
      on_graph h := Λ.on_lim (pg _) (.of_forall fun i => (B i).on_graph h)
      far X I a h := by
        obtain ⟨X, m, rfl⟩ := Λ.surjective X
        exact m.imp fun S o => ⟨o.1, fun g d => Λ.lim_perm g (pg a) ▸ sends (P.perm_mem g (pg a)) m m fun i => (B i).keeps h (o.2 i) d⟩
      swaps s t X := by
        obtain ⟨X, m, rfl⟩ := Λ.surjective X
        exact Λ.lim_perm _ m ▸ sends (pg _) m (P.perm_mem _ m) fun i => (B i).swaps s t _ }
  have names (r : Name Γ) c (h : ∀ᶠ i in 𝒰, c ≤ (B i).objectiveFunctional r ((B i).X r)) := H.le (D := r.D) (px r) (fun i => (B i).bd_X r)
    (((((tendsto_finsetSum .univ fun b _ => Λ.tendsto_rk (P.inf (pt (r.S b)) (P.comap (f := r.p b) (px r)))).const_mul (r.a : ℝ)).add
      ((Λ.tendsto_rk (px r)).const_mul r.w)).add (((Λ.tendsto_rk (px r)).pow 2).const_mul r.β)).const_sub c)
    (h.mono fun i l => by unfold objectiveFunctional at l; linarith)
  let ω : ApproximationWithSubspaces Γ := ⟨⟨A, F, fun s u => (steps s u).1⟩, ⟨fun h => (H.le (pg _) (fun i => (B i).bd_graph _) tendsto_const_nhds (.of_forall fun i => (B i).good.mor h)).2,
    by unfold Approx.fine; simp [Γ.weight_eq]⟩, fun r => Λ.lim fun i => (B i).X r,
    fun r => (names r _ (low r.stage).choose_spec).1, fun r => Λ.on_lim (px r) (.of_forall fun i => (B i).on_X r)⟩
  have e {n} (t : Term Γ n) : Λ.lim (fun i => (B i).val t) ≤ ω.val t := by
    induction t with
    | bot => exact Λ.lim_bot.le
    | graph a => exact (Λ.lim_comap _ (pg a)).le
    | step s u f => exact (Λ.lim_comap f ((lim s).mem u)).trans_le (Lin.Sub.comap_mono f ((lim s).near.le u))
    | inf s t a b => exact (Λ.lim_inf (pt s) (pt t)).trans_le (inf_le_inf a b)
    | comap f t a => exact (Λ.lim_comap f (pt t)).trans_le (Lin.Sub.comap_mono f a)
    | perm g t a => exact (Λ.lim_perm g (pt t)).trans_le ((perm g).mono a)
    | name => exact le_rfl
  refine ⟨ω, ⟨ex, fun s u => (steps s u).2⟩, ?_⟩
  rintro (_ | r) c h
  · exact ge_of_tendsto (((lim base).tends.norm (lim base).unifSq).pow 2) h
  · have := (names r c h).2
    simp only [Λ.lim_inf (pt _) (P.comap (px r)), Λ.lim_comap _ (px r)] at this
    refine (sub_le_iff_le_add.1 this).trans ?_
    simp only [← add_assoc, score, objectiveFunctional]; gcongr; exact e _

theorem exists_final (A : Flagged Γ) (good : A.Good) (err : Err A.L 0) (degree_flagStep_nonneg : ∀ s u, 0 ≤ dg (fun _ => 0) (A.F.y s u)) :
    ∃ ω : ApproximationWithSubspaces Γ, ω.IsExact ∧ Optimal sharp score ω ∧ ‖A.F.y base‖ ^ 2 ≤ ‖ω.F.y base‖ ^ 2 := by
  classical
  let a : ApproximationWithSubspaces Γ := ⟨A, good, fun _ => ⊥, by simp, by simp⟩
  have t := a.le_sharp err degree_flagStep_nonneg
  have := NeBot.mono inferInstance t
  obtain ⟨G, le, _, low, H⟩ := exists_optimal (sharp (Γ := Γ)) score
  have first := low .first (fun _ => a) _ (tendsto_const_pure.mono_right t) (by simp [Stage.not_lt_first]) fun _ => le_rfl
  let C := {p : Stage Γ × ℝ // ∀ᶠ y in G, p.2 ≤ score p.1 y} × Site × ℝ
  choose B b using fun i : Finset C × ℕ =>
    ((eventually_all_finset i.1).2 fun p _ => p.1.2.and (le (eventually_sharp p.2.1 p.2.2 (Nat.one_div_pos_of_nat (n := i.2))))).exists
  let 𝒰 := Ultrafilter.of (atTop ×ˢ atTop : Filter (Finset C × ℕ))
  have snd : Tendsto Prod.snd 𝒰.toFilter atTop := tendsto_snd.mono_left (Ultrafilter.of_le _)
  have : Unbounded 𝒰.toFilter := ⟨_, snd⟩
  have mem (p : C) : ∀ᶠ i : Finset C × ℕ in 𝒰, p ∈ i.1 := by simpa using (tendsto_fst.mono_left (Ultrafilter.of_le _)).eventually_ge_atTop ({p} : Finset C)
  have ev {j c} (h : ∀ᶠ y in G, c ≤ score j y) : ∀ᶠ i in 𝒰, c ≤ score j (B i) := (mem (⟨(j, c), h⟩, base, 0)).mono fun i m => (b i _ m).1
  obtain ⟨ω, ex, h⟩ := exists_limit 𝒰 B (by
      simp only [sharp, tendsto_iInf, tendsto_principal]; intro p ε q
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.comp snd).eventually_le_const q, mem (⟨(_, _), first _ (sub_one_lt _)⟩, p)] with i l m
      exact ⟨Err.mono (b i _ m).2.1 l, (neg_le_neg l).trans (b i _ m).2.2⟩) (by
      rintro (_ | r); exact ⟨_, ev (first _ (sub_one_lt _))⟩
      obtain ⟨u, t, e, k⟩ := exists_rename r (fun _ => ⊥) (by simp)
      exact ⟨_, ev (low r.stage u 0 t e (fun y => by simp [k, objectiveFunctional, mul_nonneg, add_nonneg]) _ (sub_one_lt _))⟩)
  exact ⟨ω, ex, H ω fun j c m => h j c (ev m), le_of_forall_lt_imp_le_of_dense fun d l => h .first d (ev (first d l))⟩

end Maass.HardSubspace₂.Condition.ApproximationWithSubspaces
