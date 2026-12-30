import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.ImitationSpace
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main
import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Correction
open Galois Set Equiv Filter Topology Lin.Sub

variable {K K' N Ω : Lin} {ι κ : Type} [Finite ι] [Finite κ] {R : Set Site} {g : Perm Site}

theorem exists_turn [Ranked N] {Θ : N.Sub (Unit ⊕ Unit)} (h : IsPacking Θ) : ∃ φ : Hom N N, ∀ {ι : Type} [Finite ι] (X : N.Sub ι), turn Θ X = φ X := by
  choose f m using fun y : N.M => h.auto.target fun _ => y
  have e x y : Sum.elim (fun _ => x) (fun _ => y) ∈ Θ ↔ x = f y () :=
    ⟨fun k => congrFun ((h.auto.eq_iff k (m y)).2 rfl) (), fun e => e ▸ m y⟩
  let θ : N.M →+ N.M := .mk' (f · ()) fun a b => ((e (f a () + f b ()) (a + b)).1 (Lin.Sub.Rel.add (R := Θ) (x := f a) (x' := f b) (m a) (m b))).symm
  have k {ι : Type} [Finite ι] (X : N.Sub ι) y : y ∈ turn Θ X ↔ (fun i => θ (y i)) ∈ X := by simp only [mem_turn, e, ← funext_iff]; simp [θ]
  have s : Function.Bijective θ := ⟨fun a b q => congrFun ((h.auto.eq_iff (m a) (m b)).1 (funext fun _ => q)) (), fun x =>
    let ⟨y, q⟩ := (h.auto.source fun _ => x).2 (by simp); ⟨y (), ((e ..).1 q).symm⟩⟩
  clear_value θ
  refine ⟨.mk' (turn Θ) (fun X Y => by ext; simp [k]) (fun f X => ?_) fun f X => by ext; simp [k, ← Mat.app_natural], fun _ => rfl⟩
  ext y; simp only [k, Lin.Sub.mem_map]; rw [s.2.comp_left.exists]
  simp [Function.comp_def, funext_iff, Mat.app_natural, s.1.eq_iff]

theorem exists_swap [Tensor K] [Tensor K'] {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] (Λ : SitedUltraproduct 𝒰 (fun _ => K) K') [Λ.Termwise]
    (h : Rich K) (r : R.Countable) (f : ∀ s ∈ R, g s = s) (X : K'.Sub ι) : ∃ Θ, On Rᶜ Θ ∧ IsPacking Θ ∧ turn Θ X = perm g X := by
  obtain ⟨X, x, rfl⟩ := Λ.surjective X
  obtain ⟨S, c, o⟩ := id x
  obtain ⟨ε, pos, t, -⟩ := exists_slow_pos (l := (𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
  choose Θ _ off p d using fun i => h.swaps g R r f (X := X i) trivial _ (pos i)
  obtain ⟨k, fix, s⟩ := exists_supported_copy (r.union (c.union (c.image g))) Θ
  generalize e : (fun i => perm (k i) (Θ i)) = Θ' at s
  have a : Families.supported _ fun i => packAlong ι (Θ' i) := Families.inter _ fun _ => Families.comap _ s
  have b : Families.supported _ fun i => ((X i).left Unit).comap (.fst : Mat (_ ⊕ ι) _) := Families.comap _ (Families.left _ x)
  have q : Λ.lim (fun i => turn (Θ' i) (X i)) = turn (Λ.lim Θ') (Λ.lim X) := by
    simp only [turn, pack]
    rw [Λ.lim_map _ (Families.inf _ a b), Λ.lim_inf a b, Λ.lim_comap _ (Families.left _ x), Λ.lim_left x]
    simp only [packAlong]; rw [Λ.lim_inter fun _ => Families.comap _ s]; simp only [Λ.lim_comap _ s]
  refine ⟨Λ.lim Θ', Λ.on_lim s (.of_forall fun i => ?_), Λ.isPacking_lim s (e ▸ fun i => (p i).perm _), ?_⟩
  · simpa only [← e, (k i).image_compl, Site.image_of_fix fun s m => fix i s (.inl m)] using On.image (off i) (k i)
  rw [← q, ← Λ.lim_perm g x]
  refine (Λ.lim_eq_iff (X := fun i => turn (Θ' i) (X i)) (Families.map _ (Families.inf _ a b)) (Families.perm_mem _ g x)).2 (squeeze_zero (by simp) (fun i => ?_) t)
  have := (d i).le
  rwa [← (perm (k i)).dist_eq, map_turn, On.fixed (o i) fun s m => fix i s (.inr (.inl m)),
    On.fixed (On.image (o i) g) fun s m => fix i s (.inr (.inr m)), congrFun e i] at this

theorem good_pack [Sited N] [Sited Ω] {φ : Lax N Ω} (h : Good φ) {Ψ : N.Sub (ι ⊕ κ)} {X : N.Sub ι} (p : Packs Ψ ⊤) (q : Packs (φ Ψ) ⊤)
    (a : Free Ψ) (b : Free X) (c : Free (X.prod (⊤ : N.Sub κ))) : pack (φ Ψ) (φ X) ≤ φ (pack Ψ X) := by
  have inj {L : Lin} {Ψ : L.Sub (ι ⊕ κ)} (p : Packs Ψ ⊤) {x} (m : x ∈ Ψ) (z : ∀ i, x (.inl i) = 0) : x = 0 :=
    funext (Sum.rec z (congrFun ((p.zero_iff (mem_iff_rel.1 m)).1 (funext z))))
  have r {L : Lin} [Ranked L] {Ψ : L.Sub (ι ⊕ κ)} (p : Packs Ψ ⊤) X : rk (Ψ ⊓ prod X ⊤) = rk X := by
    rw [← rk_map_eq (f := .fst) fun x (m : x ∈ Ψ ⊓ prod X ⊤) z => inj p m.1 (by simpa [funext_iff] using z)]; simp [Lin.Sub.prod, Lin.Sub.map_inf_comap, p.map_fst]
  have free : Free (Ψ ⊓ X.prod ⊤) := fun μ _ Y i => by
    obtain ⟨S, T, s, t, d, x, y⟩ := i.exists_countable
    obtain ⟨U, u, o, o'⟩ := Site.exists_large ((eventually_on Ψ).and (eventually_on X))
    obtain ⟨g, f, off⟩ := exists_copy s t u d
    rw [← (perm g).rk_eq, perm_tens, On.fixed x f, r p, ← (perm g).rk_eq Y]
    have i₁ := On.indep o (On.image y g) off; have i₂ := On.indep o' (On.image y g) off
    generalize perm g Y = Y at i₁ i₂
    refine le_antisymm ?_ ?_
    · rw [← b i₂, ← rk_map_eq (f := .pull fun z : ι × μ => (.inl z.1, z.2)) (X := (Ψ ⊓ X.prod ⊤).tens Y) fun x m z => funext fun w =>
        congrFun (inj p ((mem_tens.1 m).1 w.2).1 fun i => by simpa using congrFun z (i, w.2)) w.1]
      exact rk_mono (map_le_iff.2 fun x m => by simp at m; simp [m])
    have k := rk_sup_add_inf (Ψ.tens Y) ((X.prod ⊤).tens Y)
    have l := rk_mono (sup_le (tens_mono (le_top (a := Ψ)) (le_refl Y)) (tens_mono (le_top (a := X.prod ⊤)) le_rfl))
    rw [tens_inf_tens, inf_idem, a i₁, c (by indep), show rk Ψ = Nat.card ι by simpa using r p ⊤] at k
    simp [Nat.card_sum] at k l ⊢; linarith
  have e : φ (Ψ ⊓ X.prod ⊤) = φ Ψ ⊓ (φ X).prod ⊤ :=
    eq_of_le_of_rk_le ((φ.inf_le ..).trans (by rw [φ.map_prod, φ.map_top])) (by rw [r q, h.rk_eq free, r p, h.rk_eq b])
  simp only [Lin.Sub.prod, Lin.Sub.comap_top, inf_top_eq] at e
  rw [pack, ← e]; exact φ.map_le ..

theorem exists_lift [Sited K] [Sited N] [Sited Ω] (σ : SitedFieldEmbedding N Ω) (τ : SitedFieldEmbedding K Ω) (h : ∀ {ι : Type} [Finite ι] (X : K.Sub ι), ∃ Y, σ Y = τ X) :
    ∃ i, σ.comp i = τ := by
  choose F e using @h
  exact ⟨⟨⟨.mk' @F (by simp [← σ.eq_iff, e, -Emb.eq_iff]) (by simp [← σ.eq_iff, e, -Emb.eq_iff]) (by simp [← σ.eq_iff, e, -Emb.eq_iff]),
    fun X => (σ.rk_eq (F X)).symm.trans (by simp [e])⟩, fun g X => σ.eq_iff.1 (show σ (F _) = σ (perm g (F X)) by simp [e])⟩, SitedFieldEmbedding.ext fun _ _ => e⟩

variable [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {j : SitedFieldEmbedding K Ω}

theorem exists_flatExt_topHasPackingsAndExchange (rich : Rich K) (h : FlatExt j) : ∃ E : Extension Ω, FlatExt (E.j.comp j) ∧ Rich E.Ω := by
  obtain ⟨new, inj, -⟩ := Site.exists_new ℕ countable_empty
  obtain ⟨I, 𝒰, _, K', _, _, Λ, _, ⟨e⟩⟩ := FlatTheory.imitation h (countable_range new) (infinite_range_of_injective inj)
  obtain ⟨u, ru, -⟩ := exists_embedding countable_empty (countable_range new) (by simp)
  obtain ⟨N, _, _, i, b, rev⟩ := exists_reveals K' (u := u) (by simpa [ru] using countable_range new)
  obtain ⟨α, sc, -⟩ := rev.exists_imitation e ru.le
  have sw {R : Set Site} {g : Perm Site} (r : R.Countable) (f : ∀ s ∈ R, g s = s) {ι : Type} [Finite ι] (X : N.Sub ι) :
      ∃ Θ, On Rᶜ Θ ∧ IsPacking Θ ∧ turn (i Θ) X = perm g X := by
    obtain ⟨Θ, o, p, e⟩ := exists_swap Λ rich (rev.countable.union (r.image u)) (fix_of_fix (g := g) (u := u) (by simpa)) (b X)
    obtain ⟨Θ, rfl⟩ := rev.shift.exists_eq (On.mono o (compl_subset_comm.1 subset_union_left))
    obtain ⟨T, t, z⟩ := exists_on Θ
    obtain ⟨k, q⟩ := Site.exists_extend (t.union r) u.injective.injOn
    rw [rev.shift.eq (On.inl z) q] at o p
    exact ⟨Θ, On.mono (on_perm.1 o) fun s m x => m (.inr ⟨s, x, (q s (.inr x)).symm⟩), by simpa using p.perm k⁻¹,
      b.eq_iff.1 (by simpa [rev.map_perm] using e)⟩
  have flat := rev.flat
  have com := isCommutative_membersOf (fun _ : Unit => α) (by simp)
  obtain ⟨N₀, _, σ, m⟩ := exists_fEmb_class com.tight fun g X x _ _ A a k => by
    rw [← (perm g⁻¹).rk_eq, perm_tens]; simpa using x (com.perm_mem (g := g⁻¹) a (by simp)) (by simpa using k.perm g⁻¹)
  obtain ⟨α, rfl⟩ := exists_lift σ α fun X => m.1 (tight_of_member com ⟨(), X, rfl⟩)
  obtain ⟨i, rfl⟩ := exists_lift σ i fun X => m.1 fun _ _ A _ k => by
    rw [mul_comm, ← flat.free X k.symm, ← rk_reindex (.prodComm ..)]; congr 1; ext; simp [and_comm]
  replace flat := FlatTheory.of_comp σ flat
  replace sc : α.comp j = i.comp Λ.diagonal := SitedFieldEmbedding.ext fun _ _ X => σ.eq_iff.1 (fEmb_congr sc X)
  have free {ι : Type} [Finite ι] (X : Ω.Sub ι) : Free (α X) := fun κ _ Y ⟨S, x, y⟩ => by
    rw [← σ.rk_eq]; simpa [tens] using m.2 ⟨Y, rfl⟩ ⟨(), X, rfl⟩ ⟨S, σ.on x, σ.on y⟩
  obtain ⟨E, φ, good, flat', ej⟩ := flat.exists_point
  obtain ⟨τ, eτ⟩ := exists_fEmb_of_good good α free
  let F := τ.range ⊔ E.j.range
  obtain ⟨τ', e₁⟩ := exists_lift F.incl τ fun X => F.exists_incl (SubField.sup_left (τ.range_self X))
  refine ⟨⟨F.lin, τ'⟩, FlatTheory.of_comp F.incl ?_, .of_image F.incl ?_⟩
  · convert (FlatTheory.ultra Λ fun _ => .refl K).trans (flat' (Λ.rich fun _ => rich)) using 1
    exact SitedFieldEmbedding.ext fun _ _ X => (fEmb_congr e₁ _).trans ((eτ _).trans ((congrArg (φ ·) (fEmb_congr sc X)).trans (ej _).symm))
  rw [← SitedFieldEmbedding.range, F.range_incl]
  refine ⟨((Λ.rich fun _ => rich).packings.image E.j).mono le_sup_right, fun g R r f ι _ Z z ε pos => ?_⟩
  let Q : Class E.Ω :=
    { Mem Z := ∃ (κ : Type) (_ : Finite κ) (X : N₀.Sub κ), ∀ Θ, IsPacking Θ → turn (i Θ) X = perm g X → turn (E.j Θ) Z = perm g Z
      top := ⟨Unit, inferInstance, ⊤, fun Θ p _ => by obtain ⟨_, e⟩ := exists_turn (p.hom E.j.toHom); simp [e]⟩
      inf := fun ⟨_, _, X, a⟩ ⟨_, _, Y, b⟩ => ⟨_, inferInstance, X.prod Y, fun Θ p k => by
        obtain ⟨_, e⟩ := exists_turn (p.hom E.j.toHom); obtain ⟨_, e'⟩ := exists_turn (p.hom i.toHom)
        specialize a Θ p; specialize b Θ p; simp only [e, e', Lax.map_prod] at a b k
        simp [e, a (by simpa using congrArg (Lin.Sub.map .fst) k), b (by simpa using congrArg (Lin.Sub.map .snd) k)]⟩
      map := fun ⟨κ, _, X, a⟩ => ⟨κ, ‹_›, X, fun Θ p k => by obtain ⟨_, e⟩ := exists_turn (p.hom E.j.toHom); simp [e, ← a Θ p k]⟩
      comap := fun ⟨κ, _, X, a⟩ => ⟨κ, ‹_›, X, fun Θ p k => by obtain ⟨_, e⟩ := exists_turn (p.hom E.j.toHom); simp [e, ← a Θ p k]⟩ }
  have gen {L : Lin} [Tensor L] [Complete L] (β : SitedFieldEmbedding L N₀) (γ : SitedFieldEmbedding L E.Ω) (a : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Free (β X))
      (e : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), γ X = φ (β X)) : γ.range.toClass ≤ Q := by
    rintro ι _ _ ⟨X, -, rfl⟩
    refine ⟨ι, ‹_›, β X, fun Θ p k => eq_of_le_of_rk_le ?_ (by simp [rk_turn (p.hom E.j.toHom)])⟩
    have al {L : Lin} [Ranked L] (ψ : Hom K' L) : Packs (ψ (packAlong ι Θ)) ⊤ := by
      simpa [rk_eq_card.1 (by simp [(p.hom ψ).rk_base] : rk (packBase (ψ Θ)) = _)] using (p.hom ψ).along ι
    have := good_pack good (al i.toHom) (by rw [← ej]; exact al E.j.toHom) (flat.free _) (a (X.left Unit)) (by simpa using a ((X.left Unit).prod (⊤ : L.Sub ι)))
    rw [← ej, ← e] at this; simp only [Hom.map_packAlong, Lax.map_left] at this
    rwa [← turn, ← turn, k, good.map_perm, ← e] at this
  have l : F.toClass ≤ Q.closure := by
    simp only [F]; rw [sup_eq_iSup, SubField.iSup_toClass]
    exact Class.closure_mono (iSup_le (Bool.rec (gen i _ (flat.free ·) ej) (gen α _ free eτ)))
  obtain ⟨Y, ⟨κ, _, X, k⟩, near⟩ := Metric.mem_closure_iff.1 (l z) _ (half_pos pos)
  obtain ⟨Θ, o, p, e⟩ := sw r f (σ X)
  refine ⟨E.j Θ, SubField.sup_right (E.j.range_self _), E.j.on o, p.hom _, (dist_triangle_right _ _ (turn (E.j Θ) Y)).trans_lt ?_⟩
  rw [dist_turn (p.hom _), k Θ p (σ.eq_iff.1 (by simpa using e)), Emb.dist_eq]; linarith

theorem exists_complements (rich : Rich K) (h : FlatExt j) : ∃ E : Extension Ω, FlatExt (E.j.comp j) ∧ ∀ X : E.Ω.Sub Unit, ∃ C, IsCompl X C := by
  obtain ⟨E, f, r⟩ := exists_flatExt_topHasPackingsAndExchange rich h
  obtain ⟨L, _, _, Λ, _⟩ := exists_fUltra (hyperfilter ℕ) fun _ => E.Ω
  exact ⟨⟨L, Λ.diagonal.comp E.j⟩, f.trans (FlatTheory.ultra Λ fun _ => .refl _), Λ.exists_isCompl fun _ => r⟩

end GaussianFoundations.Nullstellensatz.Correction
