import Gln.GaussianModel.Ramanujan.Variety.Koszul.Regularity
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems

noncomputable section

namespace RamanujanBound.Variety.Mod
open Finset CategoryTheory Filter

variable {k : Type} [CommRing k] {X : Variety k} {σ : Type} [Fintype σ] {M N : X.Mod} {s : σ → X.Form} {g h : X.G}

theorem exists_sum_smul (hs : X.NoZero s) (h : ∀ T : Finset σ, M.Good (g - ∑ j ∈ T, (s j).deg)) {m : M} (hm : m ∈ M.deg g) :
    ∃ v : σ → M, (∀ j, v j ∈ M.deg (g - (s j).deg)) ∧ ∑ j, (s j).val • v j = m :=
  let _ := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  (koszulExact_of_good hs fun T _ => by convert h Tᶜ using 1; rw [← sum_add_sum_compl T]; abel).exists_sum hm

theorem Regular.mem_spanDeg {S : X.System σ} (hM : M.Regular S.deg g) {r n : ℕ} (hr : Fintype.card σ ≤ r + 1) (hn : r ≤ n) {m : M}
    (hm : m ∈ M.deg (g + n • S.deg)) : m ∈ M.spanDeg {g + r • S.deg} := by
  induction n, hn using Nat.le_induction generalizing m with
  | base => exact Mod.mem_spanDeg hm rfl
  | succ n _ ih =>
    obtain ⟨v, hv, rfl⟩ := exists_sum_smul (s := S.form) S.irr_le (fun T => by
      obtain ⟨j, e⟩ := exists_add_of_le (by have := card_le_univ T; omega : #T ≤ n + 1)
      convert hM j using 1
      simp only [System.form_deg, sum_const, e]; module) hm
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (ih (by simpa [succ_nsmul, ← add_assoc] using hv j))

theorem null_of_ray (hh : X.Ample h) (z : ∀ n : ℕ, M.deg (g + n • h) = ⊥) : X.Null M := M.induction (fun a m hm =>
  mem_torsion_iff_forms.2 fun x =>
    have ⟨n, hn⟩ := (hh.eventually_generated (g - a)).exists
    have ⟨t, ht, nx⟩ := hn x
    ⟨⟨_, t, ht⟩, nx, (z n).le (M.smul_mem' ht hm)⟩) fun _ _ => add_mem

theorem quot_deg_eq_bot {S : Submodule X.A M} [M.Homog S] (h : ∀ m ∈ M.deg g, m ∈ S) : (M.quot S).deg g = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ ⟨m, hm, e⟩ => e ▸ (Submodule.Quotient.mk_eq_zero _).2 (h m hm)

theorem Regular.null_quot {S : X.System σ} (hM : M.Regular S.deg g) (hS : X.Ample S.deg) {r : ℕ} (hr : Fintype.card σ ≤ r + 1) :
    X.Null (M ⧸ M.spanDeg {g + r • S.deg}) :=
  null_of_ray (M := M.quot _) (g := g + r • S.deg) hS fun n => quot_deg_eq_bot fun _ hm => hM.mem_spanDeg hr (r.le_add_right n) (M.mem_of_eq hm (by module))

theorem Good.sub_of_null {S : Submodule X.A M} [M.Homog S] (hM : M.Good g) (h : X.Null (M ⧸ S)) (onto : ∀ m ∈ M.deg g, m ∈ S) : (M.sub S).Good g :=
  good₁ (f := M.incl S) (g := M.toQuot S) Subtype.val_injective (LinearMap.exact_subtype_mkQ S) S.mkQ_surjective hM
    ((good_of_null (M := M.quot S) h).2 (quot_deg_eq_bot onto))

theorem good_ker (f : N ⟶ M) (h : X.Null (M ⧸ f.hom.range)) (hN : N.Good g) (hM : M.Good g) (onto : ∀ m ∈ M.deg g, m ∈ f.hom.range) :
    (ker f).Good g :=
  good₁ (f := N.incl _) (g := toImage f) Subtype.val_injective (fun x => Subtype.ext_iff.trans (LinearMap.exact_subtype_ker_map f.hom x))
    (toImage_surjective f) hN (hM.sub_of_null h onto)

theorem Regular.ker {S : X.System σ} (hM : M.Regular S.deg g) (hS : X.Ample S.deg) {r : ℕ} (hr : Fintype.card σ ≤ r + 1) (f : N ⟶ M)
    (hN : N.Regular S.deg (g + r • S.deg)) (onto : ∀ m ∈ M.deg (g + r • S.deg), m ∈ f.hom.range) : (ker f).Regular S.deg (g + r • S.deg) :=
  have le : M.spanDeg {g + r • S.deg} ≤ f.hom.range := spanDeg_le.2 fun _ e => e ▸ onto
  fun n => good_ker f ((hM.null_quot hS hr).of_surjective _ (Submodule.factor_surjective le)) (hN n) (hM.add r n) fun _ hm =>
    le (hM.mem_spanDeg hr (r.le_add_right n) (M.mem_of_eq hm (by module)))

variable (M g) in
def coverDeg : X.free (fun _ : M.deg g => -g) ⟶ M :=
  ⟨Finsupp.linearCombination X.A Subtype.val, fun h => sum_mem fun m _ => M.smul_mem' ((Submodule.mem_iInf _).1 h m) m.2 (by simp)⟩

theorem range_coverDeg : (M.coverDeg g).hom.range = M.spanDeg {g} := (Finsupp.range_linearCombination _).trans (by simp [spanDeg])

variable [X.Projective]

theorem _root_.RamanujanBound.Variety.Polarises.eventually_regular (hh : X.Polarises h) (M : X.Mod) [Module.Finite X.A M] (g : X.G) :
    ∀ᶠ r : ℕ in atTop, M.Regular h (g + r • h) :=
  (eventually_forall_ge_atTop.2 (hh.eventually_good M g)).mono fun r H n => by simpa [add_smul, add_assoc] using H _ (r.le_add_right n)

theorem eventually_cover (hh : X.Polarises h) (hg : X.Generated h) (g : X.G) : ∀ᶠ r : ℕ in atTop, ∃ r' : ℕ, ∀ M : X.Mod, M.Regular h g →
    X.Null (M ⧸ M.spanDeg {g + r • h}) ∧ (∀ n ≥ r, ∀ m ∈ M.deg (g + n • h), m ∈ M.spanDeg {g + r • h}) ∧
      (ker (M.coverDeg (g + r • h))).Regular h (g + r' • h) := by
  obtain ⟨l, S, rfl⟩ := hg.exists_fin
  obtain ⟨j, hj⟩ := (hh.eventually_regular X.O 0).exists
  filter_upwards [eventually_ge_atTop l] with r hr
  replace hr : Fintype.card (Fin l) ≤ r + 1 := by simp; omega
  refine ⟨r + j, fun M hM => ⟨hM.null_quot hh.ample hr, fun _ hn _ => hM.mem_spanDeg hr hn, hM.ker hh.ample (by omega) _ (fun n => ?_) fun _ hm => ?_⟩⟩
  · exact good_free.2 fun _ => by convert hj n using 1; module
  · exact range_coverDeg.ge (hM.mem_spanDeg hr (r.le_add_right j) hm)

def Resolved {X : Variety k} : X.Mod → List X.G → Prop
  | _, [] => True
  | M, b :: l => ∃ (ι : Type) (f : X.free (fun _ : ι => -b) ⟶ M), X.Null (M ⧸ f.hom.range) ∧ (ker f).Resolved l

theorem exists_cover (hh : X.Polarises h) : ∃ m : ℕ, ∀ g, ∃ r r' : ℕ, ∀ M : X.Mod, M.Regular (m • h) g →
    X.Null (M ⧸ (M.coverDeg (g + r • h)).hom.range) ∧ (ker (M.coverDeg (g + r • h))).Regular (m • h) (g + r' • h) := by
  obtain ⟨m, hg, hm⟩ := (hh.ample.generated.and (eventually_ne_atTop 0)).exists
  refine ⟨m, fun g => ?_⟩
  obtain ⟨r, r', H⟩ := (eventually_cover (hh.nsmul hm) hg g).exists
  refine ⟨r * m, r' * m, fun M hM => ?_⟩
  rw [mul_smul, mul_smul, range_coverDeg]
  exact ⟨(H M hM).1, (H M hM).2.2⟩

theorem exists_resolved (hh : X.Polarises h) (g : X.G) (n : ℕ) :
    ∃ l : List ℕ, l.length = n ∧ ∀ M : X.Mod, M.Regular h g → M.Resolved (l.map fun j => g + j • h) := by
  obtain ⟨m, H⟩ := exists_cover hh
  suffices ∃ l : List ℕ, l.length = n ∧ ∀ M : X.Mod, M.Regular (m • h) g → M.Resolved (l.map fun j => g + j • h) from
    this.imp fun _ a => ⟨a.1, fun M r => a.2 M (r.nsmul m)⟩
  induction n generalizing g with
  | zero => exact ⟨[], rfl, fun _ _ => trivial⟩
  | succ n ih =>
    obtain ⟨r, r', H⟩ := H g
    obtain ⟨l, rfl, hl⟩ := ih (g + r' • h)
    exact ⟨r :: l.map (r' + ·), by simp, fun M hM => ⟨_, _, (H M hM).1, by simpa [Function.comp_def, add_smul, add_assoc] using hl _ (H M hM).2⟩⟩

theorem exists_finset_H_eq_bot (hh : X.Polarises h) (g : X.G) : ∃ B : Finset X.G, ∀ M : X.Mod, M.Regular h g →
    ∀ a, (∀ b ∈ B, ∀ i, (X.O.H (i + 1)).deg (a - b) = ⊥) → ∀ i, (M.H (i + 1)).deg a = ⊥ := by
  obtain ⟨N, hN⟩ := X.exists_H_eq_zero
  have key a (l : List X.G) (M : X.Mod) (hM : M.Resolved l) (z : ∀ b ∈ l, ∀ i, (X.O.H (i + 1)).deg (a - b) = ⊥) i (hi : N ≤ i + l.length) :
      (M.H (i + 1)).deg a = ⊥ := by
    induction l generalizing M i with
    | nil => exact (Submodule.eq_bot_iff _).2 fun c _ => hN M _ (Nat.le_succ_of_le hi) c
    | cons b l ih =>
      obtain ⟨ι, f, null, r⟩ := hM
      exact ShortExact.bot₃ (f := incl _ f.hom.ker) (g := f) (.ker null) (H_free_eq_bot.2 fun _ => sub_eq_add_neg a b ▸ z b (by simp) i)
        (ih _ r (fun b hb => z b (by simp [hb])) _ (by simp at hi; omega))
  obtain ⟨l, e, hl⟩ := exists_resolved hh g N
  exact ⟨(l.map fun j => g + j • h).toFinset, fun M hM a z i => key a _ M (hl M hM) (fun b hb => z b (List.mem_toFinset.2 hb)) i (by simp [e])⟩

theorem eventually_H_eq_bot {h' : X.G} (hh : X.Polarises h) (hh' : X.Ample h') (g a : X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ M : X.Mod, M.Regular h g → ∀ i, (M.H (i + 1)).deg (a + n • h') = ⊥ := by
  obtain ⟨B, H⟩ := exists_finset_H_eq_bot hh g
  filter_upwards [B.eventually_all.2 fun b _ => hh'.eventually_H_eq_bot (M := X.O) .of_finite (a - b)] with n z M hM
  exact H M hM _ fun b hb => sub_add_eq_add_sub a b (n • h') ▸ z b hb

theorem exists_H_eq_bot (hh : X.Polarises h) (g a : X.G) :
    ∃ r : ℕ, ∀ M : X.Mod, M.Regular h g → ∀ n ≥ r, ∀ i, (M.H (i + 1)).deg (a + n • h) = ⊥ :=
  (eventually_atTop.1 (eventually_H_eq_bot hh hh.ample g a)).imp fun _ H M hM n hn => H n hn M hM

end RamanujanBound.Variety.Mod
