import Gln.GaussianModel.QuaternionForms.Zeros.Product.Maps

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Products
open scoped NNReal

variable {J A B B' B'' B₁ D R R' R'' R₁ ι ι' ι'' κ : Type} [NRing A] [NRing B] [NRing B'] [NRing B''] [NRing B₁] [NRing D] [NRing R] [NRing R']
  [NRing R''] [NRing R₁] [Fintype ι] [Fintype ι'] [Fintype ι''] [Fintype κ]

namespace Products

variable {Z : Variety B R ι} {Y : Variety B₁ R₁ κ} {P : Variety B' R' ι'} {Q : Variety B'' R'' ι''}

variable (Z) in
theorem exists_base [HasConst B'] (φ : B →ᵣ B') (e : ι ≃ ι') : ∃ (P : Variety B' (RTensor₂ φ Z.alg) ι') (π : Z.Hom P),
    P.alg = RTensor₂.inl φ Z.alg ∧ π.base = φ ∧ π.ring = RTensor₂.inr φ Z.alg ∧ π.line = e.toEmbedding := by
  have a : (Germ.of (Series.constHom ι' B')).comap φ = ((germ Z.act).map (recast φ e.toEmbedding)).comap Z.alg := by simp
  obtain ⟨ρ, -, o, l, r⟩ := RTensor₂.exists_act (z := ()) φ Z.alg (Series.constHom ι' B').toAct ((recast φ e.toEmbedding).toAct.comp Z.act)
    (germ_eq.1 a) (Apart.commutes (by apart)) apart_unit apart_unit
  have : ρ.Unital := ⟨by simp [o]⟩
  have c : Carries (germ Z.act) (germ ρ) φ (RTensor₂.inr φ Z.alg) e.toEmbedding := ⟨1, by rw [one_smul]; exact germ_eq.2 r⟩
  obtain ⟨P, a, x, p⟩ := exists_variety (x := germ ρ) (RTensor₂.serves_inl φ Z.serves) (germ_eq.2 l)
    (fun i => leg Z φ (RTensor₂.inr φ Z.alg) (e.symm i)) (fun i => by simpa using c.fits (e.symm i)) fun i j n => c.legs (e.symm.injective.ne n)
  rw [← x] at c
  exact ⟨P, mkHom c (by simp [a]) (by simp [p, param_leg]) fun j o => (o (e.surjective j)).elim, a, rfl, rfl, rfl⟩

theorem exists_glue [Finite J] {C S I : J → Type} [∀ j, NRing (C j)] [∀ j, NRing (S j)] [∀ j, Fintype (I j)] {Z : ∀ j, Variety (C j) (S j) (I j)}
    {π : ∀ j, (Z j).Hom P} {σ : ∀ j, (Z j).Hom Q} (p : Variety.IsProduct π) (s : Spans P.alg fun j => (π j).ring)
    (q : Pairwise fun i j => (σ i).Indep (σ j)) (φ : B' →ᵣ B'') (f : R' →ᵣ R'') (l : ι' ↪ ι'') (alg : ∀ c, f (P.alg c) = Q.alg (φ c))
    (b : ∀ j, (σ j).base = φ.comp (π j).base) (r : ∀ j, (σ j).ring = f.comp (π j).ring) (m : ∀ j, (σ j).line = (π j).line.trans l) :
    ∃ τ : P.Hom Q, τ.base = φ ∧ ∀ j, τ.comp (π j) = σ j := by
  have c : Carries (germ P.act) (germ Q.act) φ f l := s.carries (germ_alg P) (germ_base alg) (fun i j n => (indep_iff.1 (p.indep n)).2)
    (fun i j n => by simpa only [r] using (indep_iff.1 (q n)).2) fun j => (carries (π j)).compare (by simpa only [b, r, m] using carries (σ j))
  refine ⟨mkHom c alg (fun i n ξ => ?_) fun i o n ξ h => ?_, rfl, fun j => Variety.Hom.ext (b j).symm (r j).symm (m j).symm⟩
  · obtain ⟨j, i, rfl⟩ := p.line i
    simpa [m, r, (π j).param] using (σ j).param (i := i) (n := n) (ξ := ξ)
  · refine s.clears (fun a => alg a ▸ clears_alg _ _ _) fun j a => ?_
    simpa [r] using hom_clears (σ j) (fun ⟨k, e⟩ => o ⟨(π j).line k, by simpa [m] using e⟩) h a

theorem exists_glue₂ {P : Variety B' R' (κ ⊕ ι)} {σ : Y.Hom P} {π : Z.Hom P} {σ' : Y.Hom Q} {π' : Z.Hom Q} (p : σ.Indep π) (q : σ'.Indep π')
    (s : Spans₂ π.ring σ.ring) (l : σ.line = .inl) (l' : π.line = .inr) (φ : B' →ᵣ B'') (f : R' →ᵣ R'') (alg : ∀ c, f (P.alg c) = Q.alg (φ c))
    (b : σ'.base = φ.comp σ.base) (b' : π'.base = φ.comp π.base) (r : σ'.ring = f.comp σ.ring) (r' : π'.ring = f.comp π.ring) :
    ∃ τ : P.Hom Q, τ.base = φ ∧ τ.ring = f ∧ ∀ i, τ.line i = i.elim σ'.line π'.line := by
  let m : κ ⊕ ι ↪ ι'' := ⟨Sum.elim σ'.line π'.line, σ'.line.injective.sumElim π'.line.injective q.line⟩
  have c : Carries (germ P.act) (germ Q.act) φ f m := by
    obtain ⟨g, e⟩ := (carries σ).compare (w := germ Q.act) (ψ := φ) (h := f) (m := m) (by rw [← b, ← r, l]; exact carries σ')
    obtain ⟨h, k⟩ := (carries π).compare (w := germ Q.act) (ψ := φ) (h := f) (m := m) (by rw [← b', ← r', l']; exact carries π')
    have t := (indep_iff.1 q).2
    rw [r, r', e, k] at t
    obtain ⟨u, i, j⟩ := Apart.exists_glue (Germ.map_apart (Germ.map_apart (indep_iff.1 p).2.symm).symm) t
    exact ⟨u, s.ext (by simp [← Germ.comap_comp, k, j]) (by simp [← Germ.comap_comp, e, i])⟩
  refine ⟨mkHom c alg ?_ fun i o n ξ h => s.clears (fun a => ?_) fun a => ?_, rfl, rfl, fun _ => rfl⟩
  · rintro (i | i) n ξ
    · have := fun ξ => σ.param (i := i) (n := n) (ξ := ξ)
      simp only [l, Embedding.inl_apply] at this
      simp [m, σ'.param, r, this]
    · have := fun ξ => π.param (i := i) (n := n) (ξ := ξ)
      simp only [l', Embedding.inr_apply] at this
      simp [m, π'.param, r', this]
  · simpa [r'] using hom_clears π' (fun ⟨k, e⟩ => o ⟨.inr k, e⟩) h a
  · simpa [r] using hom_clears σ' (fun ⟨k, e⟩ => o ⟨.inl k, e⟩) h a

variable (Z) in
theorem alg_injective : Injective Z.alg := fun a b e => by
  obtain ⟨w, l⟩ := exists_frame Z.act
  have h := (Z.act_alg (c := fresh w 0 a) (fresh_off l)).symm
  rw [map_fresh w Z.alg, e, ← map_fresh w Z.alg, Z.act_alg (fresh_off l)] at h
  simpa using congrArg MvPowerSeries.constantCoeff h

def tower (ρ : Act R (MvPowerSeries ι B)) (τ : Act R' (MvPowerSeries κ R)) (e : κ ⊕ ι ≃ ι') : Act R' (MvPowerSeries ι' B) :=
  ((Series.renameHom e.toEmbedding).comp Series.uncurryHom).toAct.comp (ρ.series.comp τ)

section
variable {ρ : Act R (MvPowerSeries ι B)} {τ : Act R' (MvPowerSeries κ R)} [ρ.Unital] [τ.Unital] (e : κ ⊕ ι ≃ ι')

instance : (tower ρ τ e).Unital := by unfold tower; infer_instance

theorem tower_base {f : R →ᵣ R'} (h : (germ τ).comap f = .of (Series.constHom κ R)) :
    (germ (tower ρ τ e)).comap f = (germ ρ).map (recast (.id B) (Embedding.inr.trans e.toEmbedding)) := by
  obtain ⟨z, h⟩ := (germ_eq_frame (ρ := τ.comp f.toAct) (τ := (Series.constHom κ R).toAct)).1 h
  refine germ_congr z fun a p => ?_
  have : τ (f a) = .C a := h a p
  simp [tower, this]

theorem tower_fibre (p : τ ⫫ Z.act) {f : A →ᵣ R'} {y : Germ A (MvPowerSeries κ B)} (h : (germ τ).comap f = y.map (recast Z.alg (.refl κ))) :
    (germ (tower Z.act τ e)).comap f = y.map (recast (.id B) (Embedding.inl.trans e.toEmbedding)) := by
  induction y with | _ σ
  obtain ⟨z, h⟩ := (germ_eq_frame (ρ := τ.comp f.toAct) (τ := (recast Z.alg (.refl κ)).toAct.comp σ)).1 h
  refine germ_congr (z, Z.act) fun a q => ?_
  have k : τ (f a) = Z.alg.series (σ a) := by simpa using h a (apart_prod.1 q).1
  have r : τ (f a) ⫫ Z.act := by have := (apart_prod.1 q).2; apart
  have : Z.act.series (τ (f a)) = (σ a).map MvPowerSeries.C := MvPowerSeries.ext fun n => by
    have := Series.coeff_apart (n := n) r
    rw [k, NHom.coeff_series, NHom.apart_iff (alg_injective Z)] at this
    simp [k, Z.act_alg this]
  simp [tower, this]

theorem tower_act {W : Variety R R' κ} {P : Variety B R' ι'} {h k : 𝔖} (p : h • W.act ⫫ Z.act) (x : germ P.act = k • germ (tower Z.act (h • W.act) e)) :
    ∃ (g h : 𝔖) (z : Frame), g • Z.act ⫫ h • W.act ∧
      ∀ a, a ⫫ z → P.act a = Series.rename e.toEmbedding (Series.uncurry ((g • Z.act).series ((h • W.act) a))) := by
  obtain ⟨z, x⟩ := germ_eq_frame.1 (x.trans Germ.smul_germ)
  exact ⟨k, k * h, z, by simpa [mul_smul] using p.symm, fun a q => by simp [x a q, tower, mul_smul]⟩

end

variable (Y Z) in
theorem exists_pair (β : B₁ →ᵣ B) : ∃ (R' : Type) (_ : NRing R') (W : Variety R R' κ) (P : Variety B R' (κ ⊕ ι)) (τ : Y.Hom W) (σ : Y.Hom P)
    (π : Z.Hom P), (Z.IsTower W P (.refl _) ∧ σ.Indep π ∧ τ.base = Z.alg.comp β ∧ τ.line = .refl κ ∧
      σ.base = β ∧ σ.ring = τ.ring ∧ σ.line = .inl ∧ π.base = .id B ∧ π.ring = W.alg ∧ π.line = .inr) ∧ Spans₂ π.ring σ.ring ∧
      ∀ (D : Type) [NRing D] (f : R →ᵣ D) (h : R₁ →ᵣ D), (∀ c, f (Z.alg (β c)) = h (Y.alg c)) →
        ∃ k : R' →ᵣ D, f = k.comp π.ring ∧ h = k.comp σ.ring := by
  have := Z.hasConst_base
  have := Z.serves.hasConst
  obtain ⟨W, τ, a, b, r, l⟩ := exists_base Y (Z.alg.comp β) (.refl κ)
  replace l : τ.line = .refl κ := l
  obtain ⟨g, e⟩ := carries τ
  obtain ⟨h, p⟩ := exists_apart_copy (W.act, g • germ Y.act) Z.act
  obtain ⟨p, q⟩ := prod_apart.1 p
  have u := tower_base (ρ := Z.act) (τ := h • W.act) (.refl _) (f := W.alg) (by simp [← Germ.smul_germ])
  have w := tower_fibre (.refl _) p (f := τ.ring) (y := h • g • (germ Y.act).map (recast β (.refl κ))) (by simp [← Germ.smul_germ, e, b, l])
  generalize t : germ (tower Z.act (h • W.act) (.refl _)) = x at u w
  have c : Carries (germ Z.act) x (.id B) W.alg .inr := ⟨1, by rw [one_smul]; exact u⟩
  have d : Carries (germ Y.act) x β τ.ring .inl := ⟨h * g, by simp [w, mul_smul]⟩
  have i : x.comap τ.ring ⫫ x.comap W.alg := by rw [u, w, ← Germ.map_copy, ← Germ.map_copy]; dsimp only at q; apart
  obtain ⟨P, alg, rfl, m⟩ := exists_variety (x := x) (Z.serves.trans W.serves) (by simp [Germ.comap_comp, u])
    (Sum.elim (leg Y β τ.ring) (leg Z (.id B) W.alg)) (Sum.rec d.fits c.fits) (by
      rintro (j | j) (k | k) n
      exacts [d.legs (by simpa using n), legs_apart i j k, legs_apart i.symm j k, c.legs (by simpa using n)])
  refine ⟨_, _, W, P, τ, mkHom d (by simp [alg, τ.ring_alg, b]) (by simp [m, param_leg]) ?_, mkHom c (by simp [alg]) (by simp [m, param_leg]) ?_,
    ⟨⟨by simp [alg], fun {j n ξ} k => ?_, fun k => ?_, tower_act _ p (k := 1) (by simp [t])⟩, indep_iff.2 ⟨fun _ _ => Sum.inl_ne_inr, i⟩, b, l, rfl, rfl, rfl, rfl, rfl,
      rfl⟩, by simpa only [mkHom_ring, a, r] using spans_tensor₂ _ _, fun D _ f k e => ?_⟩
  · rintro (j | j) o n ξ k
    · simp at o
    obtain ⟨_, -, rfl⟩ := param_leg.1 (m (.inr j) ▸ k)
    exact fun _ => clears_of_germ i _ _
  · rintro (j | j) o n ξ k
    · obtain ⟨_, -, rfl⟩ := param_leg.1 (m (.inl j) ▸ k)
      exact fun _ => clears_of_germ i.symm _ _
    simp at o
  · rw [m]; exact param_leg.2 (τ.param.1 (l ▸ k))
  · rw [m]; exact param_leg.2 ⟨_, k, rfl⟩
  · replace e : ∀ c, f (Z.alg.comp β c) = k (Y.alg c) := e
    exact ⟨RTensor₂.lift f k e, by simp [a], by simp [r]⟩

end Products

namespace Variety

theorem exists_baseChange (Z : Variety B R ι) [HasConst B'] (φ : B →ᵣ B') (e : ι ≃ ι') :
    ∃ (R' : Type) (_ : NRing R') (P : Variety B' R' ι') (π : Z.Hom P), π.base = φ ∧ π.line = e.toEmbedding :=
  let ⟨P, π, _, b, _, l⟩ := exists_base Z φ e; ⟨_, _, P, π, b, l⟩

theorem exists_tower (Y : Variety B R₁ κ) (Z : Variety B R ι) :
    ∃ (R' : Type) (_ : NRing R') (W : Variety R R' κ) (P : Variety B R' (κ ⊕ ι)) (τ : Y.Hom W) (σ : Y.Hom P) (π : Z.Hom P),
      Z.IsTower W P (.refl _) ∧ σ.Indep π ∧ τ.base = Z.alg ∧ τ.line = .refl κ ∧
        σ.base = .id B ∧ σ.ring = τ.ring ∧ σ.line = .inl ∧ π.base = .id B ∧ π.ring = W.alg ∧ π.line = .inr :=
  let ⟨_, _, W, P, τ, σ, π, h, _⟩ := exists_pair Z Y (.id B); ⟨_, _, W, P, τ, σ, π, h⟩

theorem exists_product [Fintype J] {S I : J → Type} [∀ j, NRing (S j)] [∀ j, Fintype (I j)] [HasConst B] (Z : ∀ j, Variety B (S j) (I j))
    (e : (Σ j, I j) ≃ ι) :
    ∃ (R : Type) (_ : NRing R) (P : Variety B R ι) (π : ∀ j, (Z j).Hom P), IsProduct π ∧ (∀ j, (π j).base = .id B) ∧
      (∀ j i, (π j).line i = e ⟨j, i⟩) ∧ ∀ {B' R' ι' : Type} [NRing B'] [NRing R'] [Fintype ι'] {Q : Variety B' R' ι'} (φ : B →ᵣ B')
        (σ : ∀ j, (Z j).Hom Q), (∀ j, (σ j).base = φ) → (Pairwise fun i j => (σ i).Indep (σ j)) →
          ∃ τ : P.Hom Q, τ.base = φ ∧ ∀ j, τ.comp (π j) = σ j := by
  let c j := (Z j).alg
  let l j : I j ↪ ι := (Embedding.sigmaMk j).trans e.toEmbedding
  obtain ⟨g, s, -⟩ := exists_separate_copies (fun j => (Z j).act) ()
  let τ j := (recast (.id B) (l j)).toAct.comp (g j • (Z j).act)
  have p : Pairwise fun i j => τ i ⫫ τ j := fun i j n => by have := s.pairwise n; simp only [τ] at *; apart
  have t j : germ (τ j) = g j • (germ (Z j).act).map (recast (.id B) (l j)) := Germ.map_copy (x := germ _)
  obtain ⟨ρ, -, o, a, r⟩ := RTensor.exists_act (z := ()) c (Series.constHom ι B).toAct τ
    (fun j => germ_eq.1 (show (germ (τ j)).comap (Z j).alg = .of _ by simp [t])) (fun i j n => (p n).commutes) apart_unit apart_unit
  have : ρ.Unital := ⟨by simp [o]⟩
  replace r j : (germ ρ).comap (RTensor.inj c j) = germ (τ j) := germ_eq.2 (r j)
  have d j : Carries (germ (Z j).act) (germ ρ) (.id B) (RTensor.inj c j) (l j) := ⟨g j, (r j).trans (t j)⟩
  have q : Pairwise fun i j => (germ ρ).comap (RTensor.inj c i) ⫫ (germ ρ).comap (RTensor.inj c j) := fun i j n => by
    simp only [r]; exact Germ.germ_apart (Germ.germ_apart (p n).symm).symm
  let L (i : Σ j, I j) := leg (Z i.1) (.id B) (RTensor.inj c i.1) i.2
  have k : Pairwise fun i j => (germ ρ).comap (L i).incl ⫫ (germ ρ).comap (L j).incl := fun ⟨j, i⟩ ⟨j', i'⟩ n => by
    obtain rfl | h := eq_or_ne j j'
    exacts [(d j).legs (by simpa using n), legs_apart (q h) i i']
  obtain ⟨P, alg, x, m⟩ := exists_variety (x := germ ρ) (RTensor.serves_base fun j => (Z j).serves) (germ_eq.2 a) (fun i => L (e.symm i))
    (fun i => by simpa [l] using (d (e.symm i).1).fits (e.symm i).2) fun i j n => k (e.symm.injective.ne n)
  replace m j i n ξ : P.Param (e ⟨j, i⟩) n ξ ↔ ∃ a, (Z j).Param i n a ∧ RTensor.inj c j a = ξ := by
    rw [m, e.symm_apply_apply]; exact param_leg
  rw [← x] at d q
  let π j : (Z j).Hom P := mkHom (d j) (fun a => by rw [alg]; exact RTensor.inj_base c j a) (m j) fun i o n ξ h a => by
    obtain ⟨⟨j', i⟩, rfl⟩ := e.surjective i
    obtain ⟨b, -, rfl⟩ := (m ..).1 h
    exact clears_of_germ (q (by rintro rfl; exact o ⟨i, rfl⟩)) a b
  have u : IsProduct π := ⟨fun i j n => indep_iff.2 ⟨fun _ _ h => n (congrArg Sigma.fst (e.injective h)), q n⟩,
    fun i => ⟨(e.symm i).1, (e.symm i).2, e.apply_symm_apply i⟩⟩
  refine ⟨_, _, P, π, u, fun _ => rfl, fun _ _ => rfl, fun {B' R' ι' _ _ _ Q} φ σ b w => ?_⟩
  have inj : Injective fun i : Σ j, I j => (σ i.1).line i.2 := fun ⟨j, i⟩ ⟨j', i'⟩ h => by
    obtain rfl | n := eq_or_ne j j'
    exacts [by simpa using h, ((w n).line _ _ h).elim]
  have h j a : (σ j).ring (c j a) = Q.alg.comp φ a := b j ▸ (σ j).ring_alg a
  refine exists_glue u (alg ▸ spans_tensor c) w φ (RTensor.lift (Q.alg.comp φ) (fun j => (σ j).ring) h)
    (e.symm.toEmbedding.trans ⟨_, inj⟩) (by simp [alg]) b (fun j => (RTensor.lift_comp_inj _ _ h j).symm) fun j => Embedding.ext fun i => ?_
  exact congrArg (fun i : Σ j, I j => (σ i.1).line i.2) (e.symm_apply_apply ⟨j, i⟩).symm

end Variety
end QuaternionForms
