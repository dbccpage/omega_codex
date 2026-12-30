import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.AnnihilatedQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Finset Bridge
open Grand.Variety (od lmul)
open scoped Grand.Volume

theorem gap_iSup_null {ι κ : Type} [Finite κ] {𝒰 : Ultrafilter ι} {R V : ι → Type} [∀ i, Ring (R i)] [∀ i, RamanujanBound.BigLength (R i)] [∀ i, Gauged (R i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Module (R i) (V i)] {X : κ → ∀ i, Submodule (R i) (V i)} {Y} (h : ∀ k, gap 𝒰 (X k) Y = 0) : gap 𝒰 (⨆ k, X k) Y = 0 := by
  have := Fintype.ofFinite κ
  rw [← sup_univ_eq_iSup]
  exact sup_induction (p := (gap 𝒰 · Y = 0)) (gap_eq_zero bot_le) (fun A a B b => by simpa [a, b] using gap_sup_le (𝒰 := 𝒰) A Y B) fun k _ => h k

theorem gap_moved {ι α : Type} {κ : α → Type} [Finite α] [∀ a, Fintype (κ a)] {𝒰 : Ultrafilter ι} {r} {L : ι → Ranks.Stage r} [∀ i, Gauged (L i).c.R] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (L i).c.R (V i)] {φ : ∀ i, (L i).B →+* Module.End (L i).c.R (V i)} {A : Subs φ} {Y} {a b : α → ∀ i, (L i).G} {D D' : ∀ i, (L i).G}
    (u : ∀ j, κ j → ∀ i, Module.End (L i).c.R (V i)) (null : ∀ j l, gap 𝒰 (fun i => ((A i).row (D i)).map (u j l i)) Y = 0)
    (split : ∀ j, ∀ᶠ i in 𝒰, ∀ x ∈ (L i).𝒜 (D' i - b j i), ∃ y : κ j → _, (∀ l, y l ∈ (L i).𝒜 (D i - a j i)) ∧ ∑ l, u j l i * φ i (y l) = φ i x) :
    gap 𝒰 (fun i => ((A i).moved (.range fun j => (a j i, b j i))).row (D' i)) Y = 0 := by
  refine bot_unique ((gap_iSup_null fun l : Σ j, κ j => null l.1 l.2).le.trans' (limsup_le_limsup ((eventually_all.2 split).mono fun i split => QuaternionForms.Gauge.mono_left _ <|
    iSup₂_le (Set.forall_mem_range.2 fun j => iSup₂_le fun x m => Submodule.map_le_iff_le_comap.2 fun ξ v => ?_))))
  obtain ⟨y, mem, e⟩ := split j x m
  rw [Submodule.mem_comap, ← e, iSup_apply, LinearMap.sum_apply]
  exact sum_mem fun l _ => Submodule.mem_iSup_of_mem ⟨j, l⟩ (Submodule.mem_map_of_mem ((A i).stable (mem l) v))

theorem Sub.le_of_one {G B S R V : Type} [AddCommGroup G] [Ring B] [SetLike S B] {𝒜 : G → S} [Ring R] [AddCommGroup V] [Module R V] {φ : B →+* Module.End R V} (A : Sub 𝒜 φ)
    {a b x} (m : x ∈ 𝒜 (b - a)) (e : φ x = 1) : A.row a ≤ A.row b := fun _ v => by simpa [e] using A.stable m v

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}

namespace Middle
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} [Variety.Consts (Legs c) X.self.Fn] {N K : ℕ}
  {far : Bool} {E : Scene c X N far} {T : ℚ} {m : NNReal} (D : Input E T m)

def Input.Kills (K : ℕ) (q : E.I × ℕ) (s : X.self.Fn) : Prop := ∀ t j, ∀ ξ ∈ D.row t (E.index K) q, (E.S q.1).onSeed (od s) • ξ ∈ D.Z j t (E.index (K + 1)) q

def Input.Clears (K k : ℕ) (b : ∀ q, (E.L q).G) : Prop := ∃ (κ : Type) (_ : Fintype κ) (s : κ → E.I × ℕ → X.self.Fn),
  (∀ l q, (E.S q.1).x (s l q) = (E.S q.1).y (s l q) ∧ D.Kills K q (s l q)) ∧
  ∀ᶠ q in E.T.𝒰, ∀ x ∈ (E.L q).𝒜 ((K + 1) • (E.L q).h - b q), ∃ y : κ → (E.L q).B, 
    (∀ l, y l ∈ (E.L q).𝒜 (degree E.ω E.base (K + 1 : ℕ) (E.index K) q - E.ψ q (k • (E.L q).h))) ∧ ∑ l, s l q * (E.ρ q).val (y l) = (E.ρ q).val x

variable {D} in
theorem Input.Sheet.IsSound.moved {S : D.Sheet} (sound : S.IsSound) {M} (good : E.terms.Good (Formal.gen M)) (lt : K < N) {ι : Type} [Finite ι] {k : ι → ℕ} {b : ι → _}
    (h : ∀ i, D.Clears K (k i) (b i)) {A : Subs fun q => onColumns M.Ω (S.carrier q).fn}
    (near : gap E.T.𝒰 (A.row (degree E.ω E.base (K + 1 : ℕ) (E.index K))) (S.top M (K + 1 : ℕ) (E.index K)) = 0) :
    gap E.T.𝒰 (fun q => (((A q).along ((S.reading.regrades q).onColumns _)).moved (.range fun i => (k i • (E.L q).h, b i q))).row ((K + 1) • (E.L q).h))
      ((S.reading.bot M).nth (K + 1)) = 0 := by
  choose κ _ s kills split using h
  let x (q) := onColumns M.Ω ((D.times q).act TestsBoundedBy.odd)
  have null (i l) : gap E.T.𝒰 (fun q => (A.row (degree E.ω E.base (K + 1 : ℕ) (E.index K)) q).map (x q (s i l q))) (S.bot M (K + 1 : ℕ) (E.index (K + 1))) = 0 :=
    bot_unique ((gap_triangle ..).trans ((add_le_add (((gap_map ..).trans_le (gap_mono le_rfl fun _ => Submodule.le_comap_map ..)).trans near.le)
      (sound.kills (t := (K + 1 : ℕ)) good (kills i l · |>.1) (kills i l · |>.2 _)).le).trans (add_zero _).le))
  refine bot_unique (le_trans (limsup_le_limsup ((eventually_all.2 split).mono fun q split => QuaternionForms.Gauge.mono _ (iSup₂_le ?_)
    (congrArg ((S.carrier q).bot (E.ω q) M).row (E.eq _ (mem_Icc.2 ⟨K.succ_pos, lt⟩) q)).ge)) (gap_iSup_null fun i => gap_iSup_null (null i)).le)
  rintro _ ⟨i, rfl⟩
  refine iSup₂_le fun z m => Submodule.map_le_iff_le_comap.2 fun ξ mem => ?_
  obtain ⟨y, m, e⟩ := split i z m
  refine Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (y := x q ((E.ρ q).val z) ξ) rfl ?_)
  simp only [← e, map_sum, map_mul, LinearMap.sum_apply, iSup_apply]
  exact Submodule.mem_iSup_of_mem i (Submodule.sum_mem_iSup fun l => ⟨_, (A q).stable (m l) mem, rfl⟩)

end Middle
end FormsAsCovers.Summit.Robustness
