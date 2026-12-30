import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.TowersEmbeddings
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.Main
import Gln.Reciprocity.FontaineMazur.Windows.Defs
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.WeightZeroTwist
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.Main

open Filter MeasureTheory NumberField FontaineMazurTheory.Character FontaineMazurTheory.Local.Infinity

namespace FontaineMazurTheory.Local.Hodge

theorem divides_of_exponents {K₀ : Type} [Group K₀] [TowerGroup K₀] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω]
    {Λ : DepthSpace} {G : Ground Λ} [Registers G] [G.SplitPlaces] {ℓ w r : ℕ} [Fact ℓ.Prime] {T₀ : Tower K₀ Ω G} {X : Window.Models}
    (windows : Window.HasWindows G T₀.places X) (carries : T₀.CarriesInfinity) {ι : Type} [Fintype ι] {σ : ι → PadicAlgCl ℓ →+* ℂ}
    {E : Subfield (PadicAlgCl ℓ)} (covers : Covers E σ) {H₀ : ι → Subgroup Gal(Ω/ℚ)} {Ψ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ}
    (C : ∀ j, Charted T₀ (σ j) (H₀ j) (Ψ j)) (lines : ∀ j, HasTracesIn E (Ψ j)) {H : Subgroup Gal(Ω/ℚ)} (le : ∀ j, H ≤ H₀ j)
    (complex : ∀ c ∈ H, ∀ e : Ω →+* ℂ, ¬ComplexEmbedding.IsConj e c) {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (ar : Arith H w τ)
    (irr : IsIrreducibleTrace H τ) (values : HasTracesIn E τ) {U : ∀ j, (C j).K → Matrix (Fin r) (Fin r) ℂ}
    (realises : ∀ j, (C j).T.Realises (σ j) H w τ (U j))
    (h : ∃ᵐ v, T₀.IsRealPlace v ∧ ∀ j, ∃ h a, (C j).T.IsComplexChart ((C j).same.equiv v) (C j).ψ h ∧
      HasExponents w (fun z => U j (h z).sheet) a ∧ ∀ i, 0 < a i ∧ a i < w) : Divides 1 H τ := by
  obtain ⟨j₀, -⟩ := covers (nonempty_complexEmbedding ℓ).some
  have : NeZero r := ⟨Nat.cast_ne_zero.1 ((realises j₀).rank_eq ▸ irr.one_ne_zero)⟩
  obtain ⟨w, rfl⟩ : ∃ n, w = n + 2 := by
    obtain ⟨_, a, -, -, inner⟩ := h.exists.choose_spec.2 j₀
    exact ⟨w - 2, by have := inner 0; omega⟩
  have large {t : Gal(Ω/ℚ) → _} : HasTracesIn E t → ∀ᶠ bad in atTop, ∀ p φ, IsGoodFrobenius bad p φ → t φ ∈ E := fun ⟨b, k⟩ =>
    (eventually_ge_atTop b).mono fun _ sub p φ g => by simpa using k p φ ⟨g.1, mt (sub ·) g.2, g.3⟩ 1
  obtain ⟨bad₀, ar⟩ := ar
  obtain ⟨bad, ⟨⟨sub, sub₀⟩, values⟩, each⟩ := ((((eventually_ge_atTop bad₀).and (eventually_ge_atTop T₀.bad)).and (large values)).and
    (eventually_all.2 fun j => (eventually_ge_atTop (C j).T.bad).and (large (lines j)))).exists
  replace ar := ar.mono sub
  obtain ⟨χ, tate⟩ := exists_isTate Ω ℓ
  have lineForm {j Ψ ψ} (l : IsLine (C j).T (σ j) (H₀ j) 1 Ψ ψ) :=
    eventually_isForm (l.arithmetic.mono (each j).1) l.isIrreducible l.realises.rank_eq
  obtain ⟨B, ⟨⟨R, form⟩, Rχ, formχ⟩, forms⟩ := (((eventually_isForm ar irr (realises j₀).rank_eq).and
    (eventually_isForm (r := 1) (tate.isArithmetic.mono (Finset.singleton_subset_iff.2 ar.ell_mem))
      (of_rank_one (isTrace_monoidHom χ) χ.map_one).2 (by simp))).and
    (eventually_all.2 fun j => (lineForm (C j).line).and (lineForm ((C j).line.dual tate)))).exists
  obtain ⟨x, cx, ex⟩ : ∃ x : Gal(Ω/ℚ) →* B.Adic, Twist.IsChar bad H x ∧ ∀ g, B.toCl (x g) = χ g :=
    have c := Twist.IsChar.of_isForm T₀ formχ le_rfl
    ⟨⟨⟨fun g => (IsForm.adic Rχ g).trace, c.map_one⟩, fun _ _ => c.map_mul trivial trivial⟩, .of_isForm T₀ formχ le_top, formχ.trace_adic⟩
  have hx p φ (g : IsGoodFrobenius bad p φ) : x φ = p := B.toCl_injective <| by
    rw [ex, map_natCast, tate.apply ⟨g.1, fun m => g.2 (Finset.mem_singleton.1 m ▸ ar.ell_mem), g.3⟩]
  obtain ⟨V, eH, adic, twist⟩ := Twist.exists_isTwist (T := T₀) cx hx form sub₀ complex
  have effective s : ∃ F : NoPoles.Effective V bad s, ∀ v,
      (∀ j, Twist.IsMonomial (C j).T w (C j).ψ (U j) ((C j).same.equiv v)) → F.Spans (F.same.equiv v) := by
    obtain ⟨e, he⟩ := exists_complexEmbedding B.j (B.embedding s)
    obtain ⟨j, place⟩ := covers e
    obtain ⟨σ', U', ψ', hU, line, agree, monomial⟩ : ∃ (σ' : _) (U' : _ → Matrix (Fin r) (Fin r) ℂ) (ψ' : _),
        (C j).T.Realises σ' H (w + 2) τ U' ∧ IsLine (C j).T σ' (H₀ j) 1 (Ψ j) ψ' ∧ (∀ y ∈ E, e y = σ' y) ∧
        ∀ v, Twist.IsMonomial (C j).T w (C j).ψ (U j) v → Twist.IsMonomial (C j).T w ψ' U' v := by
      rcases place with k | k
      · exact ⟨_, _, _, realises j, (C j).line, k, fun _ => id⟩
      · exact ⟨_, _, _, Twist.realises_conj (realises j), isLine (C j).line.arithmetic (Twist.realises_conj (C j).line.realises), k,
          fun _ m => m.conjugate⟩
    obtain ⟨⟨R₁, form₁⟩, R₂, form₂⟩ := forms j
    obtain ⟨W, eW, zero, factor, spans⟩ := Twist.exists_twists (s := s) tate cx ex hx form hU (C j).conductor (each j).1 line (le j) form₁ form₂
      (E := E) (fun y m => he ▸ agree _ m) fun p φ g => ⟨values p φ g, (each j).2 p φ g⟩
    exact ⟨{
      Sheets := (C j).K, tower := (C j).T, same := (C j).same, places_eq := (C j).places_eq, emb_eq := (C j).emb_eq
      carries := (C j).carries, Index := Fin (w + 1), twist := W, sub_eq := fun a => (eW a).trans eH.symm, weightZero := zero
      factor := ⟨w, by simpa only [eH, adic] using factor⟩ }, fun v k => spans _ (monomial _ (k j))⟩
  choose F spans using effective
  obtain ⟨𝔞, collapse⟩ := Legs.exists_ideals windows
  exact Twist.divides_of_not_hasPole hx form eH adic <| NoPoles.not_hasPole twist carries (fun 𝒱 b => ⟨𝔞, collapse 𝒱 b⟩) F <|
    h.mono fun v => .imp_right fun k s => spans s v fun j => have ⟨_, _, chart, e, inner⟩ := k j; Twist.isMonomial chart e inner

end FontaineMazurTheory.Local.Hodge
