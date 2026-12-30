import Gln.GaussianModel.QuaternionForms.Zeros.Product.BaseChangeTowers

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Products
open scoped NNReal

variable {k A B B' B₁ R R' R₁ ι ι' κ : Type} [OpField k] [NRing A] [NRing B] [NRing B'] [NRing B₁] [NRing R] [NRing R']
  [NRing R₁] [Fintype ι] [Fintype ι'] [Fintype κ] {Z : Variety B R ι} {Y : Variety B₁ R₁ κ} {P : Variety B' R' ι'}
  {T : Line k A} {c : k →ᵣ B} {x : ι → A →ᵣ R} {c' : k →ᵣ B'} {x' : ι' → A →ᵣ R'}

namespace Products

theorem power_germ (h : Z.IsPower T c x) : ∃ g : ι → 𝔖, (Pairwise fun i j => g i • germ T.act ⫫ g j • germ T.act) ∧
    ∀ i, (germ Z.act).comap (x i) = (g i • germ T.act).map (recast c (.punit i)) :=
  let ⟨g, z, p, e⟩ := h.act
  ⟨g, fun _ _ n => Germ.germ_apart (Germ.germ_apart (p n).symm).symm, fun i => germ_congr z (e i)⟩

theorem power_carries (h : Z.IsPower T c x) (i) : Carries (germ T.act) (germ Z.act) c (x i) (.punit i) :=
  let ⟨g, _, e⟩ := power_germ h; ⟨g i, by simp [e]⟩

theorem power_apart (h : Z.IsPower T c x) {i j} (n : i ≠ j) : (germ Z.act).comap (x i) ⫫ (germ Z.act).comap (x j) := by
  obtain ⟨g, p, e⟩ := power_germ h
  rw [e, e]; exact Germ.map_apart (Germ.map_apart (p n).symm).symm

end Products

namespace Variety

theorem exists_isPower [HasConst B] (T : Line k A) {d : k →ᵣ A} (s : d.Serves) (act : ∀ a, a ⫫ T.act → T.act (d a) = .C a)
    (c : k →ᵣ B) (alg : B →ᵣ R) (x : ι → A →ᵣ R) (e : ∀ i a, x i (d a) = alg (c a)) (generate : alg.range ⊔ ⨆ i, (x i).range = ⊤)
    (lift : ∀ (S : Type) [NRing S] (β : B →ᵣ S) (φ : ι → A →ᵣ S), (∀ i a, φ i (d a) = β (c a)) →
      ∃ ψ : R →ᵣ S, ψ.comp alg = β ∧ ∀ i, ψ.comp (x i) = φ i) : ∃ Z : Variety B R ι, Z.alg = alg ∧ Z.IsPower T c x := by
  have serves : alg.Serves := by
    obtain ⟨Q, l, m⟩ := alg.exists_moves
    refine NHom.serves_iff.2 fun a => (m a).1 (spans_of_eq generate Q (fun a => l ⟨a, rfl⟩) (fun i a => (m _).2 (.of_comp (ψ := c) ?_)) a)
    exact (show (x i).comp d = alg.comp c from NHom.ext (e i)) ▸ (s.moves a).map (x i)
  obtain ⟨g, p, -⟩ := exists_separate_copies (fun _ : ι => T.act) ()
  let τ i := (recast c (.punit i)).toAct.comp (g i • T.act)
  replace p : Pairwise fun i j => τ i ⫫ τ j := fun i j n => by have := p.pairwise n; simp only [τ] at *; apart
  have t i : germ (τ i) = g i • (germ T.act).map (recast c (.punit i)) := Germ.map_copy (x := germ _)
  obtain ⟨Q, _, χ, β, φ, -, inj, a, r⟩ := Act.exists_joint (z := ()) (Series.constHom ι B).toAct τ (by simp [τ])
    (fun _ => Apart.commutes (by apart)) (fun i j => (eq_or_ne i j).elim (· ▸ Act.commutes_self _) fun n => (p n).commutes) apart_unit apart_unit
  have : χ.Unital := ⟨by simpa using a.one⟩
  replace a : (germ χ).comap β = .of (Series.constHom ι B) := germ_eq.2 a
  replace r i : (germ χ).comap (φ i) = germ (τ i) := germ_eq.2 (r i)
  replace act : (germ T.act).comap d = .of (Series.constHom Unit k) := germ_congr T.act act
  obtain ⟨ψ, rfl, w⟩ := lift Q β φ fun i => DFunLike.congr_fun (Act.hom_eq_of_agrees inj (φ := (φ i).comp d) (ψ := β.comp c)
    (germ_eq.1 (show (germ χ).comap ((φ i).comp d) = (germ χ).comap (β.comp c) by simp [Germ.comap_comp, a, r, t, act])))
  simp only [← w, Germ.comap_comp] at a r
  let L (i : ι) : Leg B R := ⟨k, A, T, c, x i⟩
  have f i : (L i).Fits ((germ χ).comap ψ) i := ⟨g i, (r i).trans (t i)⟩
  have q : Pairwise fun i j => ((germ χ).comap ψ).comap (x i) ⫫ ((germ χ).comap ψ).comap (x j) := fun i j n => by
    simp only [r]; exact Germ.germ_apart (Germ.germ_apart (p n).symm).symm
  obtain ⟨Z, h, y, m⟩ := exists_variety serves a L f q
  exact ⟨Z, h, by intros; rw [m]; rfl, act_legs L f q y, h ▸ generate⟩

namespace IsPower

theorem exists_hom (h : Z.IsPower T c x) (h' : P.IsPower T c' x') (β : B →ᵣ B') (φ : R →ᵣ R') (l : ι ↪ ι') (const : ∀ a, β (c a) = c' a)
    (alg : ∀ b, φ (Z.alg b) = P.alg (β b)) (var : ∀ i a, φ (x i a) = x' (l i) a) : ∃ π : Z.Hom P, π.base = β ∧ π.ring = φ ∧ π.line = l := by
  have s := spans_of_eq h.generate
  have e i : φ.comp (x i) = x' (l i) := NHom.ext (var i)
  obtain rfl : β.comp c = c' := NHom.ext const
  have k : Carries (germ Z.act) (germ P.act) β φ l := s.carries (germ_alg Z) (germ_base alg) (fun _ _ => power_apart h)
    (fun i j n => by simpa only [e] using power_apart h' (l.injective.ne n)) fun i => (power_carries h i).compare (e i ▸ power_carries h' (l i))
  refine ⟨mkHom k alg (by simp [h.param, h'.param, var]) fun j o n ξ p => s.clears (fun a => alg a ▸ clears_alg _ _ _) fun i a => ?_, rfl, rfl, rfl⟩
  obtain ⟨b, -, rfl⟩ := h'.param.1 p
  exact var i a ▸ clears_of_germ (power_apart h' fun e => o ⟨i, e⟩) a b

theorem indep {c₁ x₁} (h : Z.IsPower T c x) (h₁ : Y.IsPower T c₁ x₁) (h' : P.IsPower T c' x') {π : Z.Hom P} {σ : Y.Hom P}
    (l : ∀ i j, π.line i ≠ σ.line j) (p : ∀ i a, π.ring (x i a) = x' (π.line i) a) (q : ∀ j a, σ.ring (x₁ j a) = x' (σ.line j) a) :
    π.Indep σ := by
  refine indep_iff.2 ⟨l, (spans_of_eq h.generate).apart ?_ fun i => ((spans_of_eq h₁.generate).apart ?_ fun j => ?_).symm⟩
  · rw [← Germ.comap_comp, germ_base π.ring_alg]; apart
  · rw [← Germ.comap_comp, germ_base σ.ring_alg]; apart
  · rw [← Germ.comap_comp, ← Germ.comap_comp, show π.ring.comp (x i) = _ from NHom.ext (p i), show σ.ring.comp (x₁ j) = _ from NHom.ext (q j)]
    exact power_apart h' (l i j).symm

theorem isTower {W : Variety R R' κ} {P : Variety B R' ι'} {c₁ x₁} (h : Z.IsPower T c x) (h₁ : W.IsPower T c₁ x₁) (h' : P.IsPower T c x')
    (e : κ ⊕ ι ≃ ι') (const : ∀ a, c₁ a = Z.alg (c a)) (alg : ∀ b, P.alg b = W.alg (Z.alg b)) (p : ∀ j a, x' (e (.inl j)) a = x₁ j a)
    (q : ∀ i a, x' (e (.inr i)) a = W.alg (x i a)) : Z.IsTower W P e := by
  refine ⟨alg, by simp [h₁.param, h'.param, p], fun m => let ⟨a, m, k⟩ := h.param.1 m; h'.param.2 ⟨a, m, k ▸ q ..⟩, ?_⟩
  obtain rfl : c₁ = Z.alg.comp c := NHom.ext const
  obtain ⟨g, r, w⟩ := power_germ h₁
  obtain ⟨m, s⟩ := exists_apart_copy (W.act, fun j => g j • germ T.act) Z.act
  obtain ⟨s, t⟩ := prod_apart.1 s
  replace t j : m • g j • germ T.act ⫫ Z.act := t.apply j
  have u := tower_base (ρ := Z.act) (τ := m • W.act) e (f := W.alg) (by simp [← Germ.smul_germ])
  replace w j : (germ (tower Z.act (m • W.act) e)).comap (x' (e (.inl j))) = (m • g j • germ T.act).map (recast c (.punit (e (.inl j)))) := by
    rw [NHom.ext (p j), tower_fibre e s (y := (m • g j • germ T.act).map (recast c (.punit j))) (by simp [← Germ.smul_germ, w])]
    simp; rfl
  replace q i : x' (e (.inr i)) = W.alg.comp (x i) := NHom.ext (q i)
  obtain ⟨k, y⟩ := (spans_of_eq h'.generate).carries (x := germ (tower Z.act (m • W.act) e)) (y := germ P.act) (f := .id _) (φ := .id _) (l := .refl _)
    (by simp [show P.alg = W.alg.comp Z.alg from NHom.ext alg, Germ.comap_comp, u]) (by simp)
    (fun i j n => by
      obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp only [w, q, Germ.comap_comp, u, Germ.comap_map]
      · have := Apart.smul m (r (i := i) (j := j) (by simpa using n)); apart
      · have := t i; apart
      · have := t j; symm; apart
      · exact Germ.map_apart (Germ.map_apart (power_apart h (by simpa using n.symm))).symm)
    (fun _ _ => power_apart h') fun i => by
      refine Carries.compare (x := germ T.act) (φ := c) (l := .punit i) ?_ (power_carries h' i)
      obtain ⟨i | i, rfl⟩ := e.surjective i
      · exact ⟨m * g i, by simp [w, mul_smul]⟩
      · exact q i ▸ (power_carries h i).trans (ψ := .id B) (m := Embedding.inr.trans e.toEmbedding) ⟨1, by rw [one_smul]; exact u⟩
  exact tower_act e s (k := k) (by simpa using y)

end IsPower
end Variety
end QuaternionForms
