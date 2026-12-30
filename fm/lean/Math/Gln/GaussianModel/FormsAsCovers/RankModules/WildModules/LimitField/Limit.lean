import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.LimitField.ExtremalPieces

noncomputable section
namespace FormsAsCovers.Labels.Degen
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding Free Good turn IsShift expressions)
open GaussianFoundations.Nullstellensatz.Spectrum (Scalars rk_pow_of_free rk_free_pow)

section Meet
variable {N : Lin} [Ranked N] {α β ι : Type} [Finite α] [Finite β] [Finite ι] (X : N.Sub α) (g : Mat β α) {Z Z' Z'' : N.Sub Unit}

def meet (Z Z' : N.Sub Unit) : ℝ := rk ((X ⊔ Z.pow α).comap g ⊓ Z'.pow β) - Nat.card β * rk Z

omit [Ranked N] in
theorem pow_le_pre (Z : N.Sub Unit) : Z.pow β ≤ (X ⊔ Z.pow α).comap g := (pow_le_comap Z g).trans (comap_mono _ le_sup_right)

theorem abs_meet_le (l : Z ≤ Z') : |meet X g Z Z'| ≤ Nat.card β * (rk Z' - rk Z) := by
  have a := rk_mono (le_inf (pow_le_pre X g Z) (pow_le_pow l))
  have b := rk_mono (inf_le_right (a := (X ⊔ Z.pow α).comap g) (b := Z'.pow β))
  rw [rk_pow] at a b
  rw [meet, abs_of_nonneg (by linarith)]; linarith

theorem meet_le_add (l : Z ≤ Z') (l' : Z' ≤ Z'') : meet X g Z Z'' ≤ meet X g Z Z' + meet X g Z' Z'' := by
  have e := rk_sup_add_inf ((X ⊔ Z.pow α).comap g ⊓ Z''.pow β) (Z'.pow β)
  have a := rk_mono (sup_le (inf_le_inf_right _ (comap_mono g (sup_le_sup_left (pow_le_pow l) X))) (le_inf (pow_le_pre X g Z') (pow_le_pow l')))
  have b := rk_mono (inf_le_inf_right (Z'.pow β) (inf_le_left (a := (X ⊔ Z.pow α).comap g) (b := Z''.pow β)))
  rw [rk_pow] at e
  unfold meet; linarith

theorem meet_raise (Q : Subquot N Unit) (V V') : meet X g (Q.raise V) (Q.raise V') / Q.size = meet (Q.lax X) g V V' := by
  have e : Q.raise ((Q.lax X ⊔ V.pow α).comap g ⊓ V'.pow β) = (X ⊔ (Q.raise V).pow α).comap g ⊓ (Q.raise V').pow β := by
    rw [← raise_pow, ← raise_pow, Q.raise_inf, Q.raise_comap, Q.raise_sup, Q.raise_lax, sup_assoc, sup_eq_right.2 (Q.le_raise (V.pow α)), sup_comm,
      ← sup_inf_assoc_of_le _ (Q.raise_le _), Lin.Sub.comap_inf, sup_comm]
    have := Q.raise_le (V'.pow β); have := pow_le_comap Q.top g
    order
  rw [div_eq_iff Q.size_pos.ne', meet, ← e, meet, Q.rk_raise, Q.rk_raise]; simp; ring

theorem rk_inf_of_meet (f : Mat β ι) (h : meet X g ⊥ Z = rk Z * meet X g ⊥ ⊤)
    (a : meet (X.prod ⊥) (g.pair f) ⊥ Z = rk Z * meet (X.prod ⊥) (g.pair f) ⊥ ⊤)
    (b : meet (X.prod ⊥) (g.pair f) Z ⊤ = (1 - rk Z) * meet (X.prod ⊥) (g.pair f) ⊥ ⊤) :
    rk ((X.comap g).map f ⊓ Z.pow ι) = rk ((X.comap g).map f) * rk Z := by
  have t (ι : Type) [Finite ι] : (⊤ : N.Sub Unit).pow ι = ⊤ := by ext; simp
  have z (ι : Type) [Finite ι] : (⊥ : N.Sub Unit).pow ι = ⊥ := by ext; simp [funext_iff]
  simp only [meet, t, z, sup_bot_eq, inf_top_eq, rk_bot, mul_zero, sub_zero, comap_pair_prod] at h a b
  have l : X.comap g ⊓ (Z.pow ι).comap f ≤ (X.prod ⊥ ⊔ Z.pow _).comap (g.pair f) := fun x m =>
    mem_sup.2 ⟨Sum.elim (g.app x) 0, by simpa using m.1, Sum.elim 0 (f.app x), by simpa using m.2, by ext (_ | _) <;> simp⟩
  replace l := rk_mono (sup_le l (pow_le_pre _ _ Z))
  generalize X.comap g = K at *
  have e := rk_exact f K
  refine le_antisymm ?_ (le_trans ?_ (rk_mono (le_inf (map_mono f inf_le_left) (map_le_iff.2 (inf_le_right.trans (pow_le_comap Z f))))))
  · have u : K.map f ⊓ Z.pow ι ≤ (K ⊓ (Z.pow ι).comap f).map f := fun _ ⟨⟨x, m, e⟩, n⟩ => ⟨x, ⟨m, mem_comap.2 (e ▸ n)⟩, e⟩
    have v := rk_exact f (K ⊓ (Z.pow ι).comap f)
    have w := rk_sup_add_inf (K ⊓ (Z.pow ι).comap f) (Z.pow β)
    have s := rk_mono (inf_le_inf_right (Z.pow β) (inf_le_left (a := K) (b := (Z.pow ι).comap f)))
    rw [inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono f bot_le)] at v
    rw [rk_pow] at w
    linear_combination rk_mono u + v - w + s + l + h + b - rk Z * e
  · have v := rk_exact f (K ⊓ Z.pow β)
    rw [inf_right_comm] at v
    linear_combination rk Z * e - v - h + a

end Meet

variable {N K : Lin} [Sited N] [Sited K] {ι κ : Type} [Finite ι] [Finite κ] {R S : Set Site} {f : Site ↪ Site} {X : N.Sub ι}

variable (N) in
structure Probe where
  {α β : Type}
  [finite : Finite α]
  [finite' : Finite β]
  X : N.Sub α
  g : Mat β α

attribute [instance] Probe.finite Probe.finite'

namespace Probe
variable (p : Probe N) {Z Z' : N.Sub Unit}

def far (Z Z' : N.Sub Unit) : ℝ := meet (perm (exists_indep (Z.prod Z') p.X).choose p.X) p.g Z Z'

theorem far_eq {g} (i : Indep (perm g p.X) Z) (i' : Indep (perm g p.X) Z') : p.far Z Z' = meet (perm g p.X) p.g Z Z' := by
  have j := (exists_indep (Z.prod Z') p.X).choose_spec
  rw [far]; generalize (exists_indep (Z.prod Z') p.X).choose = k at j
  obtain ⟨h, a, b⟩ := exists_conj (g := g * k⁻¹) j.symm (by simpa [perm_mul] using Indep.symm ((GaussianFoundations.Apart _).prod i.symm i'.symm))
  have x := congrArg (Lin.Sub.map .fst) b; have y := congrArg (Lin.Sub.map .snd) b
  rw [← Hom.map_map, Lin.Sub.map_fst_prod] at x; rw [← Hom.map_map, Lin.Sub.map_snd_prod] at y
  rw [meet, ← (perm h).rk_eq]; simp [meet, a, x, y, perm_mul]

theorem isGain : IsGain R p.far := by
  have all (Z Z' Z'' : N.Sub Unit) : ∃ g, Indep (perm g p.X) Z ∧ Indep (perm g p.X) Z' ∧ Indep (perm g p.X) Z'' := by
    obtain ⟨S, c, o⟩ := exists_on_family ![Z, Z', Z'']
    exact (exists_on_compl c p.X).imp fun g x => ⟨(On.indep_compl (o 0) x).symm, (On.indep_compl (o 1) x).symm, (On.indep_compl (o 2) x).symm⟩
  refine ⟨⟨Nat.card p.β, fun {Z Z'} _ _ l => ?_⟩, fun {Z Z' Z''} _ _ _ l l' => ?_⟩
  · obtain ⟨g, a, b, -⟩ := all Z Z' Z
    rw [p.far_eq a b]; exact abs_meet_le _ _ l
  · obtain ⟨g, a, b, c⟩ := all Z Z' Z''
    rw [p.far_eq a b, p.far_eq a c, p.far_eq b c]; exact meet_le_add _ _ l l'

theorem symmetric : Symmetric R p.far := fun {h} Z Z' _ => by
  obtain ⟨S, c, o⟩ := exists_on_family ![Z, Z']
  obtain ⟨g, x⟩ := exists_on_compl c p.X
  have a : Indep _ Z := (On.indep_compl (o 0) x).symm
  have b : Indep _ Z' := (On.indep_compl (o 1) x).symm
  rw [p.far_eq a b, p.far_eq (g := h * g) (perm_mul h g p.X ▸ a.perm h) (perm_mul h g p.X ▸ b.perm h), eq_comm, meet, ← (perm h).rk_eq]
  simp [meet, perm_mul]

end Probe

variable {I : Type} {𝒰 : Ultrafilter I} {Q : I → Piece N f} (Λ : UltraOn 𝒰 (Families.supported fun i => (Q i).lin) K) [Λ.Termwise]

theorem exists_terms {Z : K.Sub ι} (s : S.Countable) (o : On Sᶜ Z) : ∃ V, Families.supported _ V ∧ (∀ i, On Sᶜ (V i)) ∧ Λ.lim V = Z := by
  obtain ⟨V, p, rfl⟩ := Λ.surjective Z
  obtain ⟨T, l, t, o⟩ := On.exists_countable o
  obtain ⟨U, u, v⟩ := id p
  obtain ⟨g, e, d⟩ := Site.exists_move_off t u s (by grind)
  exact ⟨_, Families.perm_mem _ g p, fun i => On.compl (On.image (v i) g) d, (Λ.lim_perm g p).trans (On.fixed o e)⟩

omit [Λ.Termwise] in
theorem tendsto_meet {X : ∀ i, (Q i).lin.Sub ι} (g : Mat κ ι) {V V'} (x : Families.supported _ X) (v : Families.supported _ V)
    (v' : Families.supported _ V') : Tendsto (fun i => meet (X i) g (V i) (V' i)) 𝒰 (𝓝 (meet (Λ.lim X) g (Λ.lim V) (Λ.lim V'))) := by
  have a := Families.sup _ x (Families.pow _ v)
  rw [meet, ← Λ.lim_pow v, ← Λ.lim_pow v', ← Λ.lim_sup x (Families.pow _ v), ← Λ.lim_comap g a, ← Λ.lim_inf (Families.comap _ a) (Families.pow _ v')]
  exact (Λ.tendsto_rk (Families.inf _ (Families.comap _ a) (Families.pow _ v'))).sub ((Λ.tendsto_rk v).const_mul _)

variable (c : (Set.range f)ᶜ.Countable)
include c

theorem supported_φ (X : N.Sub ι) : Families.supported (fun i => (Q i).lin) fun i => (Q i).φ X :=
  (exists_on X).imp fun _ o => ⟨o.1, fun i => ((Q i).good c).on o.2⟩

def limφ : Lax N K := ⟨fun X => Λ.lim fun i => (Q i).φ X, by simp, by simp, fun {_ _ _ _ g X Y} l =>
  (Λ.lim_mono (supported_φ c X) (Families.comap _ (supported_φ c Y)) (.of_forall fun i => (Q i).φ.le_comap l)).trans (Λ.lim_comap g (supported_φ c Y)).le⟩

omit [Λ.Termwise] in
theorem limφ_apply : limφ Λ c X = Λ.lim fun i => (Q i).φ X := rfl

theorem good_limφ : Good (limφ Λ c) := by
  have h i := (Q i).good c
  have p {ι : Type} [Finite ι] := supported_φ (Q := Q) (ι := ι) c
  refine ⟨by simp [limφ_apply, Piece.φ_perm, p], ?_, fun a => tendsto_nhds_unique (Λ.tendsto_rk (p _)) (by simp [(h _).rk_eq a]),
    fun a b s i => by simp [limφ_apply, (h _).map_sup a b s i, p]⟩
  rintro ι _ A a κ _ Y ⟨S, x, y⟩
  obtain ⟨Y, q, rfl⟩ := Λ.surjective Y
  obtain ⟨g, k, T, e, e', o⟩ := Λ.exists_apart (p A) q x y
  replace p := Families.perm_mem _ g (p A); replace q := Families.perm_mem _ k q
  rw [limφ_apply, ← e, ← e', ← Λ.lim_tens p q]
  exact tendsto_nhds_unique ((Λ.tendsto_rk (Families.tens _ p q)).congr fun i => ((h i).free a).perm g ⟨T, o i⟩) ((Λ.tendsto_rk p).mul (Λ.tendsto_rk q))

omit [Λ.Termwise] in
theorem turn_limφ {a : Op N} (h : Free a.graph) (e : ∀ i, ∃ b : Op (Q i).lin, b.graph = (Q i).φ a.graph) :
    turn (limφ Λ c a.graph) (limφ Λ c X) ≤ limφ Λ c (turn a.graph X) := by
  have x := supported_φ (Q := Q) c X
  have y := supported_φ (Q := Q) c a.graph
  refine le_trans (le_of_eq ?_) (Λ.lim_mono ?_ (supported_φ c _) (.of_forall fun i => (Q i).turn_φ h (e i).choose_spec))
  · simp (disch := in_families) only [limφ_apply, turn, pack, packAlong, Λ.lim_map, Λ.lim_inf, Λ.lim_comap, Λ.lim_left]
    rw [Λ.lim_inter fun _ => Families.comap _ y]; simp only [Λ.lim_comap _ y]
  · simp only [turn, pack, packAlong]; in_families

theorem even_expression (r : R.Countable) (fix : ∀ s ∈ R, f s = s) {x : Probe N → ℝ} (even : ∀ p, Even 𝒰 Q R p.far (x p)) {C : K.Sub ι}
    (m : expressions (limφ Λ c) C) : ∃ S : Set Site, S.Countable ∧ ∀ Z : K.Sub Unit, On Sᶜ Z → rk (C ⊓ Z.pow ι) = rk C * rk Z := by
  obtain ⟨α, β, _, _, A, g, u, rfl⟩ := m
  obtain ⟨S, s, a⟩ := exists_on A
  refine ⟨S ∪ R, s.union r, fun Z o => ?_⟩
  have key (p : Probe N) (a : On S p.X) {Z} (z : On (S ∪ R)ᶜ Z) :
      meet (limφ Λ c p.X) p.g ⊥ Z = rk Z * x p ∧ meet (limφ Λ c p.X) p.g Z ⊤ = (1 - rk Z) * x p := by
    obtain ⟨V, v, o, rfl⟩ := exists_terms Λ (s.union r) z
    obtain ⟨g, e, w⟩ := exists_shift_eq f (On.inl (T := R) a)
    have val i {V V'} (o : On (S ∪ R)ᶜ V) (o' : On (S ∪ R)ᶜ V') : p.far ((Q i).raise V) ((Q i).raise V') / (Q i).size = meet ((Q i).φ p.X) p.g V V' := by
      rw [p.far_eq ⟨_, e ▸ w, (Q i).on_raise c o⟩ ⟨_, e ▸ w, (Q i).on_raise c o'⟩, ← e, meet_raise]; rfl
    obtain ⟨t, t'⟩ := even p (fun i => On.mono ((Q i).on_raise c (o i)) (Set.compl_subset_compl.2 fun s m => ⟨s, .inr m, fix s m⟩)) (Λ.tendsto_rk v)
    exact ⟨tendsto_nhds_unique (Λ.lim_bot (ι := Unit) ▸ tendsto_meet Λ p.g (supported_φ c _) (Families.bot _) v)
        (t.congr fun i => by simpa using val i (Class.bot _) (o i)),
      tendsto_nhds_unique (Λ.lim_top (ι := Unit) ▸ tendsto_meet Λ p.g (supported_φ c _) v (Families.top _))
        (t'.congr fun i => by simpa using val i (o i) (Class.top _))⟩
  have one (p : Probe N) (a : On S p.X) : meet (limφ Λ c p.X) p.g ⊥ ⊤ = x p := by simpa using (key p a (Class.top _)).1
  have b : On S (A.prod (⊥ : N.Sub ι)) := by in_class
  have h := key ⟨A, g⟩ a o
  have k := key ⟨_, g.pair u⟩ b o
  rw [← one _ a] at h; rw [← one _ b] at k
  dsimp only at k; erw [Lax.map_prod, Lax.map_bot] at k
  exact rk_inf_of_meet _ g u h.1 k.1 k.2

end FormsAsCovers.Labels.Degen
