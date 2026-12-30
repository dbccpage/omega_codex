import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Defs

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

set_option maxHeartbeats 600000

section
variable {K R₂ Λ Ω : Type} [OpField K] [OpField R₂] [Ring Λ] {d k : ℕ} {X : Polarised K Unit d} {G : Gauge Λ} (M : Presentation X.Lim Λ k) (π : Rep X.Lim)
  (Φ : ℚ × ℚ → ℚ × ℚ → R₂ → X.Lim)

def prods (e : ℚ) (A : Set (Row X.Lim k Ω)) (𝔞 : Set ((ℚ × ℚ) × R₂)) (D : ℚ × ℚ) : Submodule Λ (Ω → M.W) :=
  ⨆ p ∈ 𝔞, (spans M π A ((D - p.1).2 - e)).map (entrywise Ω M (π ((D - p.1).2 - e) (D.2 - e) (ev (Φ (D - p.1) D p.2))))

variable (G) in
def bulk (P : Formal X.Lim k) (𝔞 𝔟 : Set ((ℚ × ℚ) × R₂)) (D : ℚ × ℚ) : ℝ≥0∞ :=
  G (prods M π Φ P.e P.gen 𝔞 D) (spans M π P.rel (D.2 - P.e) ⊔ prods M π Φ P.e P.gen 𝔟 D)

def Under (τ : ℚ) (A B : Set (Row X.Lim k Ω)) : Prop := ∀ᶠ μ in scaledLengthModels X, ∀ t ≤ τ, spans M μ.π A t ≤ spans M μ.π B t

variable {M π Φ} {Φ' : ℚ × ℚ → ℚ × ℚ → R₂ → X.Lim} {𝓢 : Graded (ℚ × ℚ) R₂} {P : Formal X.Lim k} {𝔞 𝔟 : Set ((ℚ × ℚ) × R₂)} {D : ℚ × ℚ} {e t T τ : ℚ}
  {A B C : Set (Row X.Lim k Ω)} {μ : ScaledLengthModel X} {y : X.Lim → R₂}

theorem under_of_subset (h : A ⊆ B) : Under M τ A B := .of_forall fun _ _ _ => spans_mono h

theorem Under.trans (h : Under M τ A B) (k : Under M τ B C) : Under M τ A C := (Eventually.and h k).mono fun _ h t l => (h.1 t l).trans (h.2 t l)

theorem Under.mono (h : Under M τ A B) (sub : B ⊆ C) : Under M τ A C := h.trans (under_of_subset sub)

theorem Under.union (h : Under M τ A C) (k : Under M τ B C) : Under M τ (A ∪ B) C :=
  (Eventually.and h k).mono fun _ h t l => spans_union.trans_le (sup_le (h.1 t l) (h.2 t l))

theorem bulk_eq : letI N := (P.presentationModule M π).box Φ; bulk G M π Φ P 𝔞 𝔟 D = G (N.ideal 𝔞 N.top D) (N.bot D ⊔ N.ideal 𝔟 N.top D) := rfl

theorem bulk_one : bulk G M π Φ P {(0, 1)} 𝔟 D = (((P.presentationModule M π).box Φ).cut 𝔟).len G D := (Fixed.len_cut (B := (P.presentationModule M π).box Φ) 𝔟 D).symm

variable (M π y Φ Φ' e T τ A 𝔞) in
def Reflects : Prop := ∀ t ≤ τ, ∃ κ : (consts X.Lim)ˣ, ∀ B ⊆ A, ∀ 𝔟 ⊆ 𝔞, spans M π (boxed y Φ' (T - e) B 𝔟) t = (prods M π Φ e B 𝔟 (t, T)).map (entrywise Ω M κ)

theorem reflects_of (h : ∀ t ≤ τ, ∃ κ : (consts X.Lim)ˣ, ∀ x ∈ A, ∀ p ∈ 𝔞, ∃ u : (consts X.Lim)ˣ, Lies unshared u.1.1 ∧ ∀ ω i, letI s := ((t, T) - p.1).2 - e
    κ * (π s (T - e) (ev (Φ ((t, T) - p.1) (t, T) p.2)) * π (s - x.deg) s (od (x.q ω i))) = π (t - p.1.1) t (od ((boxRow y Φ' (T - e) x p).q ω i)) * u) :
    Reflects M π Φ Φ' 𝔞 e T τ A y := fun t l => (h t l).imp fun κ h B sub 𝔟 le => by
  simp only [spans, boxed, prods, iSup_image2, Submodule.map_iSup]
  rw [iSup₂_comm]
  refine biSup_congr fun p i => biSup_congr fun x m => ?_
  obtain ⟨u, off, eq⟩ := h x (sub m) p (le i)
  simp only [Row.span, map_lin, eq]
  exact (lin_unit M (isShut_const_elim M _) _ off).symm

theorem gauge_unit (κ : (consts X.Lim)ˣ) (U V : Submodule Λ (Ω → M.W)) : G (U.map (entrywise Ω M κ)) (V.map (entrywise Ω M κ)) = G U V :=
  (G.map_le ..).antisymm <| le_trans (by simp only [map_entrywise, Units.inv_mul, map_one, Module.End.one_eq_id, Submodule.map_id, le_rfl])
    (G.map_le (entrywise Ω M κ⁻¹.1) ..)

variable [NeZero d] (maps : 𝓢.Maps μ.𝓡 Prod.snd Φ)
include maps

theorem prods_le (mem : ∀ x ∈ A, x.In μ.𝓡) (sub : 𝔞 ⊆ 𝓢.all) : prods M μ.π Φ e A 𝔞 D ≤ spans M μ.π A (D.2 - e) := iSup₂_le fun p m =>
  Submodule.map_le_iff_le_comap.2 (μ.stable mem (by rw [sub_sub_sub_cancel_right]; exact maps.mem (Graded.mem_sub (sub m) D)))

theorem prods_fixed (sub : 𝔞 ⊆ 𝓢.all) : (prods M μ.π Φ e A 𝔞 D).map (entrywise Ω M (μ.π (D.2 - e) (D.2 - e) (ev (Φ D D 1)))) = prods M μ.π Φ e A 𝔞 D := by
  simp only [prods, Submodule.map_iSup _ fun _ : (ℚ × ℚ) × R₂ => _, Submodule.map_iSup _ fun _ : _ ∈ 𝔞 => _, map_entrywise]
  refine biSup_congr fun p m => ?_
  have i := Graded.mem_sub (sub m) D
  rw [← μ.is.isRep.mul (s := ev _) (s' := ev _) (μ.full.move even (by rw [sub_sub_sub_cancel_right]; exact maps.mem (𝓢.one_mem' D)))
    (μ.full.move even (by rw [sub_sub_sub_cancel_right]; exact maps.mem i)), ← map_mul, maps.one_mul i]

omit maps [NeZero d] in
theorem prods_one : prods M π Φ e A {(0, 1)} D = (spans M π A (D.2 - e)).map (entrywise Ω M (π (D.2 - e) (D.2 - e) (ev (Φ D D 1)))) := by
  rw [prods, iSup_singleton]; dsimp only; rw [sub_zero]

theorem prods_le_one (mem : ∀ x ∈ A, x.In μ.𝓡) (sub : 𝔞 ⊆ 𝓢.all) : prods M μ.π Φ e A 𝔞 D ≤ prods M μ.π Φ e A {(0, 1)} D := by
  rw [prods_one, ← prods_fixed maps sub]; exact Submodule.map_mono (prods_le maps mem sub)

theorem Reflects.gauge (h : Reflects M μ.π Φ Φ' (insert (0, 1) (𝔞 ∪ 𝔟)) P.e T τ (P.gen ∪ P.rel) y) (mem : ∀ x ∈ P.rel, x.In μ.𝓡) (sub : 𝔞 ∪ 𝔟 ⊆ 𝓢.all) (l : t ≤ τ) :
    G (spans M μ.π (productSubquotient y Φ' T 𝔞 𝔟 P).gen t) (spans M μ.π (productSubquotient y Φ' T 𝔞 𝔟 P).rel t) = bulk G M μ.π Φ P 𝔞 𝔟 (t, T) := by
  obtain ⟨κ, h⟩ := h t l
  rw [union_subset_iff] at sub
  dsimp only
  rw [spans_union, h P.gen (by simp) 𝔞 (by grind), h P.gen (by simp) 𝔟 (by grind), h P.rel (by simp) _ (by simp), ← Submodule.map_sup, gauge_unit]
  refine le_antisymm (le_trans ?_ (G.map_le (entrywise P.Ω M (μ.π ((t, T).2 - P.e) ((t, T).2 - P.e) (ev (Φ (t, T) (t, T) 1)))) _ _))
    (G.anti_right (sup_le_sup_right (prods_le maps mem (singleton_subset_iff.2 𝓢.one_mem)) _))
  rw [Submodule.map_sup, prods_fixed maps sub.1, prods_fixed maps sub.2, prods_one]

theorem bulk_scale {μ' : ScaledLengthModel X} (maps' : 𝓢.Maps μ'.𝓡 Prod.snd Φ) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (mem : ∀ x ∈ P.gen ∪ P.rel, x.In μ.𝓡)
    (mem' : ∀ x ∈ P.gen ∪ P.rel, x.In μ'.𝓡) (top : D.2 - P.e ≤ μ.τ) (le : μ.τ ≤ μ'.τ) (sub : ∀ p ∈ 𝔞 ∪ 𝔟, p ∈ 𝓢.all ∧ (D - p.1).2 - P.e ≤ μ.τ) :
    (bulk G M μ.π Φ P 𝔞 𝔟 D).toReal / μ.ν = (bulk G M μ'.π Φ P 𝔞 𝔟 D).toReal / μ'.ν := by
  have full : HasConsts (common μ.𝓡 μ'.𝓡) := fun c m => ⟨μ.full c m, μ'.full c m⟩
  have rows {A t} (s : A ⊆ P.gen ∪ P.rel) (l : t ≤ μ.τ) := natural_spans (M := M) (A := A) full (fun x m ω i => ⟨mem x (s m) ω i, mem' x (s m) ω i⟩) l
  have gen {𝔠} (s : 𝔠 ⊆ 𝔞 ∪ 𝔟) : Natural (entrywise P.Ω M) (common μ.𝓡 μ'.𝓡) μ.τ (D.2 - P.e) (prods M · Φ P.e P.gen 𝔠 D) := fun π π' κ h =>
    show _ ≤ (prods M π' Φ P.e P.gen 𝔠 D).comap _ from iSup₂_le fun p m ξ j => have i := Graded.mem_sub (sub p (s m)).1 D
      Submodule.mem_iSup_of_mem p <| Submodule.mem_iSup_of_mem m <| (rows subset_union_left (sub p (s m)).2).map (s := ev (Φ (D - p.1) D p.2))
        (full.move even (by rw [sub_sub_sub_cancel_right]; exact ⟨maps.mem i, maps'.mem i⟩)) top h ξ j
  have := (gen subset_union_left).scale (G := G) (B := fun π => spans M π P.rel (D.2 - P.e) ⊔ prods M π Φ P.e P.gen 𝔟 D) (μ := μ) (μ' := μ') (fun π π' κ h =>
    show _ ≤ (spans M π' P.rel (D.2 - P.e) ⊔ prods M π' Φ P.e P.gen 𝔟 D).comap _ from sup_le (fun _ m => Submodule.mem_sup_left (rows subset_union_right top h _ m))
      fun _ m => Submodule.mem_sup_right (gen subset_union_right h _ m)) top (gauge_ne_top fin _ _) (fun _ _ m => m.1) (fun _ _ m => m.2) le_rfl le
  have fixed {μ : ScaledLengthModel X} (maps : 𝓢.Maps μ.𝓡 Prod.snd Φ) :
      (prods M μ.π Φ P.e P.gen 𝔞 D).map (entrywise P.Ω M (μ.π (D.2 - P.e) (D.2 - P.e) 1)) = prods M μ.π Φ P.e P.gen 𝔞 D := by
    rw [← prods_fixed maps fun p m => (sub p (.inl m)).1, map_entrywise,
      μ.is.isRep.one_mul (s := ev _) (μ.full.move even (by rw [sub_sub_sub_cancel_right]; exact maps.mem (𝓢.one_mem' D)))]
  rwa [fixed maps, fixed maps'] at this

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n} {ν : ℝ} {τ e t T : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ Φ' : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R} {Λ Ω : Type} [Ring Λ] [Fintype Ω] {k : ℕ} {G : Gauge Λ} {M : Presentation c.R Λ k} {A B : Set (Row c.R k Ω)}
  {𝔞 𝔟 : Set ((ℚ × ℚ) × c.square.R)} {P : Formal c.R k}

variable (n) in
structure Room (ν : ℝ) (τ : ℚ) : Prop where
  pos : 0 < ν
  top : 0 ≤ τ
  small : ν * τ ^ (2 * frank n - 2) < 1

variable (c) in
def images (ν : ℝ) (τ : ℚ) : Filter (ℚ × ℚ → ℚ × ℚ → c.square.R → c.R) := c.square.graded.large.bind fun 𝓢 => 𝓟 {Φ | IsDirect c.Q c.mem false ν τ 𝓢 Φ}

theorem eventually_images {p : _ → Prop} : (∀ᶠ Φ in images c ν τ, p Φ) ↔ ∀ᶠ 𝓢 in c.square.graded.large, ∀ Φ, IsDirect c.Q c.mem false ν τ 𝓢 Φ → p Φ := eventually_bind

theorem Room.exists_direct (h : Room n ν τ) (y) {p : _ → Prop} (large : ∀ᶠ 𝓢 in c.square.graded.large, p 𝓢) :
    ∃ 𝓢 Φ, IsDirect c.Q c.mem y ν τ 𝓢 Φ ∧ 𝓢.all.Countable ∧ p 𝓢 := by
  obtain ⟨F, sub, count, all⟩ := Graded.eventually_large.1 large
  obtain ⟨Φ, is⟩ := Blur.ModuleRanks.exists_direct (Q := c.Q) (mem := c.mem) y h.pos h.top h.small sub count
  exact ⟨.closure F, Φ, is.mono (Graded.closure_mono subset_union_left), Graded.countable_closure count, all _ Graded.subset_closure⟩

theorem Room.neBot (h : Room n ν τ) : (images c ν τ).NeBot := forall_mem_nonempty_iff_neBot.1 fun s m =>
  have ⟨_, Φ, is, _, k⟩ := h.exists_direct false ((eventually_images (p := (· ∈ s))).1 m); ⟨Φ, k Φ is⟩

theorem areSquareEquations_one : AreSquareEquations c {(0, 1)} := ⟨finite_singleton _, fun e => e ▸ ⟨c.square.graded.one_mem, le_rfl, .of_fixed smul_one⟩⟩

theorem AreSquareEquations.union (a : AreSquareEquations c 𝔞) (b : AreSquareEquations c 𝔟) : AreSquareEquations c (𝔞 ∪ 𝔟) := ⟨a.1.union b.1, Or.rec a.2 b.2⟩

theorem AreSquareEquations.mono (b : AreSquareEquations c 𝔟) (sub : 𝔞 ⊆ 𝔟) : AreSquareEquations c 𝔞 := ⟨b.1.subset sub, fun m => b.2 (sub m)⟩

theorem AreSquareEquations.large (a : AreSquareEquations c 𝔞) : ∀ᶠ 𝓢 in c.square.graded.large, 𝔞 ⊆ 𝓢.all := Graded.eventually_subset (fun _ m => (a.2 m).1) a.1.countable

theorem large_relationSites {s} (m : s ∈ (sections c.R).sec t) : ∀ᶠ 𝓢 in c.square.graded.large, moveHom relationSites (onX c s) ∈ 𝓢.sec (0, t) :=
  Graded.eventually_mem (Layer.graded_move relationSites (Setup.snd_mem (c := c) m))

theorem large_rows (a : Rows A) : ∀ᶠ 𝓢 in c.square.graded.large, ∀ x ∈ A, ∀ ω i, moveHom relationSites (onX c (x.q ω i)) ∈ 𝓢.sec (0, x.deg) :=
  a.1.eventually_all.2 fun x m => eventually_all.2 fun ω => eventually_all.2 fun i => large_relationSites ((a.2 x m).2 ω i)

theorem mirror_row (h : IsDirect c.Q c.mem true ν τ 𝓢 Φ) (h' : IsDirect c.Q c.mem false ν τ 𝓢 Φ') {s a D f} (ms : moveHom relationSites (onX c s) ∈ 𝓢.sec (0, a)) (mf : f ∈ 𝓢.sec D)
    (off : Lies (range spare)ᶜ f) (t T T₀) : letI E := ((t, T) : ℚ × ℚ) - ((0, a) + D); letI g := moveHom relationSites (onX c s) * f
    moveHom berth (Φ E (t, T) g) = ev (Φ ((t, T₀) - D) (t, T₀) f) * od s ∧
      moveHom evenSiteEmbedding (Φ' E (t, T) g) = od (moveHom paritySiteEmbedding (moveHom berth (Φ' ((0, T) - ((0, a) + D)) (0, T) g))) := by
  have x := Graded.mem_sub (p := ((0, a), _)) ms (t, T)
  have y := Graded.mem_sub (p := (D, f)) mf ((t, T) - (0, a))
  constructor
  · rw [← sub_sub, h.isRep.mul x y]
    dsimp only at x ⊢
    rw [moveHom_onX] at x ⊢
    have : Φ ((t, T) - (0, a)) (t, T) (onX c (moveHom relationSites s)) = ev (moveHom relationSites s) * Φ ((t, T) - (0, a)) ((t, T) - (0, a)) 1 := h.other (s := moveHom relationSites s) x (sub_zero t)
    have z := Graded.mem_sub (p := (D, f)) mf (t, T₀)
    rw [this, mul_assoc, h.isRep.one_mul y, h.shift y z (by simp [first]) (sub_zero t), map_mul, berth_direct h z off, (Variety.commute_evenEmbedding_oddEmbedding ..).eq]
    simp only [ev, od, QuaternionForms.moveHom_apply, Variety.move_move']
    congr 2; exact Function.Embedding.ext Layer.berth_relationSites
  rw [evenSiteEmbedding_direct h' (Graded.mem_sub (p := ((0, a) + D, _)) (𝓢.mul_mem ms mf) (t, T)) (lies_both ((QuaternionForms.lies_move relationSites (Nominal.lies _)).mono
    (by rintro _ ⟨s, -, rfl⟩; simp [evenSpareSiteEmbedding, relationSites])) (off.mono (compl_subset_compl.2 (range_subset_iff.2 fun _ => ⟨_, rfl⟩)))), sub_sub_cancel]

theorem eventually_reflects (h : IsDirect c.Q c.mem true ν τ 𝓢 Φ) (count : 𝓢.all.Countable) (room : Room n ν τ) (a : Rows A) (eqs : AreSquareEquations c 𝔞) (sub : 𝔞 ⊆ 𝓢.all)
    (top : T - e ≤ τ) : ∀ᶠ Φ' in images c ν τ, ∀ᶠ μ in scaledLengthModels c.M.X, Reflects M μ.π Φ Φ' 𝔞 e T τ A (onX c) := by
  obtain ⟨F, inside, cF, all⟩ := Graded.eventually_large.1 ((large_rows a).and eqs.large)
  obtain ⟨has, le⟩ := all _ Graded.subset_closure
  obtain ⟨Ψ, is, same⟩ := h.extend inside cF
  replace is := is.mono (𝓢' := .closure F) (Graded.closure_mono fun _ m => .inl (.inr m))
  refine eventually_images.2 <| (Graded.eventually_subset inside cF).mono fun 𝓢' big Φ' h' => ?_
  replace h' := h'.mono (Graded.closure_le.2 big); replace cF := Graded.countable_closure cF
  filter_upwards [eventually_mirror is h' cF room.top room.small, scaledLengthModels_ring (large_maps h count), a.eventually] with μ ⟨κ, off, eq⟩ maps mem
  refine reflects_of fun t l => ⟨κ (t, T - e), fun x mx p mp => ⟨κ ((t, T - e) - ((0, x.deg) + p.1)), off _, fun ω i => ?_⟩⟩
  have key := eq (Graded.mem_sub (p := ((0, x.deg) + p.1, _)) (Graded.mul_mem _ (has x mx ω i) (le mp)) (t, T - e)) ⟨l, top⟩
  obtain ⟨one, two⟩ := mirror_row is h' (has x mx ω i) (le mp) (eqs.2 mp).2.2 t (T - e) T
  have j := Graded.mem_sub (sub mp) (t, T)
  dsimp only at key
  rw [one, two, same _ _ _ j, show ((t, T - e) - ((0, x.deg) + p.1) : ℚ × ℚ).2 = ((t, T) - p.1).2 - e - x.deg by dsimp; ring,
    show ((t, T - e) - ((0, x.deg) + p.1) : ℚ × ℚ).1 = t - p.1.1 by simp] at key
  rw [← μ.is.isRep.mul (s := ev (Φ ((t, T) - p.1) (t, T) p.2)) (s' := od (x.q ω i)) (μ.full.move even (by rw [sub_sub_sub_cancel_right]; exact maps.mem j))
    ((mem x mx).od μ.full _ ω i)]
  exact key

theorem rows_boxed (a : Rows A) (eqs : AreSquareEquations c 𝔞) (T) : ∀ᶠ Φ in images c ν τ, Rows (boxed (onX c) Φ T A 𝔞) := eventually_images.2 <| by
  filter_upwards [large_rows a, eqs.large] with 𝓢 has sub Φ h
  refine ⟨a.1.image2 _ eqs.1, forall_mem_image2.2 fun x mx p mp => ⟨(eqs.2 mp).2.1, fun ω i => ?_⟩⟩
  have := direct_in (T := T) (src := x.src) h (fun i => 𝓢.mul_mem (has x mx ω i) (sub mp)) () i
  dsimp only at this ⊢
  rwa [show ((0, x.deg) + p.1 : ℚ × ℚ).1 = p.1.1 from zero_add _] at this

variable (room : Room n ν τ)
include room

theorem eventually_len_slab_eq_bulk_div (h : IsDirect c.Q c.mem true ν τ 𝓢 Φ) (count : 𝓢.all.Countable) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (p : P.Fits (sections _) e) (a : AreSquareEquations c 𝔞)
    (b : AreSquareEquations c 𝔟) (sub : 𝔞 ∪ 𝔟 ⊆ 𝓢.all) (top : T - P.e ≤ τ) (l : t ≤ τ) :
    ∀ᶠ Φ' in images c ν τ, ∀ᶠ μ in scaledLengthModels c.M.X, (productSubquotient (onX c) Φ' T 𝔞 𝔟 P).len M G t = (bulk G M μ.π Φ P 𝔞 𝔟 (t, T)).toReal / μ.ν := by
  filter_upwards [eventually_reflects (M := M) (𝔞 := insert (0, 1) (𝔞 ∪ 𝔟)) h count room (rows_union.2 ⟨p.gen, p.rel⟩) (areSquareEquations_one.union (a.union b)) (insert_subset 𝓢.one_mem sub) top,
    rows_boxed p.gen a (T - P.e), rows_boxed p.gen b (T - P.e), rows_boxed p.rel areSquareEquations_one (T - P.e)] with Φ' key x y z
  filter_upwards [key, x.len fin (rows_union.2 ⟨z, y⟩) 0 t, scaledLengthModels_ring (large_maps h count), p.rel.eventually] with μ key eq maps mem
  rw [sub_zero] at eq
  rw [← key.gauge maps mem sub l]; exact eq

theorem under_boxed (h : Within M A B) (a : Rows A) (b : Rows B) (eqs : AreSquareEquations c 𝔞) (top : T ≤ τ) :
    ∀ᶠ Φ in images c ν τ, Under M τ (boxed (onX c) Φ T A 𝔞) (boxed (onX c) Φ T B 𝔞) := by
  obtain ⟨𝓢, Φ, is, count, sub⟩ := room.exists_direct true eqs.large
  refine (eventually_reflects (M := M) is count room (rows_union.2 ⟨a, b⟩) eqs sub ((sub_zero T).trans_le top)).mono fun Φ' key => (key.and h).mono fun μ ⟨key, h⟩ t l => ?_
  obtain ⟨κ, key⟩ := key t l
  rw [sub_zero] at key
  rw [key A subset_union_left 𝔞 subset_rfl, key B subset_union_right 𝔞 subset_rfl]
  exact Submodule.map_mono (iSup₂_mono fun _ _ => Submodule.map_mono (h _))

theorem under_one (a : Rows A) (eqs : AreSquareEquations c 𝔞) (top : T ≤ τ) : ∀ᶠ Φ in images c ν τ, Under M τ (boxed (onX c) Φ T A 𝔞) (boxed (onX c) Φ T A {(0, 1)}) := by
  replace eqs := eqs.union areSquareEquations_one
  obtain ⟨𝓢, Φ, is, count, sub⟩ := room.exists_direct true eqs.large
  refine (eventually_reflects (M := M) is count room a eqs sub ((sub_zero T).trans_le top)).mono fun Φ' key => ?_
  filter_upwards [key, scaledLengthModels_ring (large_maps is count), a.eventually] with μ key maps mem t l
  obtain ⟨κ, key⟩ := key t l
  rw [sub_zero] at key
  rw [key A subset_rfl 𝔞 subset_union_left, key A subset_rfl _ subset_union_right]
  exact Submodule.map_mono (prods_le_one maps mem (subset_union_left.trans sub))

end FormsAsCovers.Summit.Robustness.Second
