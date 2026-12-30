import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.BoundedSubmodules.SubmoduleInequalities
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.BoundedSubmodules.ConjugateMean
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.BoundedSubmodules.ShallowApproximation

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {k L Ω : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] [Tensor Ω] [Complete Ω] [Products Ω] {ι : Type}
  {S U : Set Site} {η : ℝ} {n : ℕ}

structure Decides (M : Kron k ι) (e : SitedFieldEmbedding k L) (N : Kron L ι) : Prop where
  sites : N.sites = M.sites
  spare : N.spare = M.spare
  letter (i) : N.letter i = up e (M.letter i)
  p : N.p = up e M.p
  q : N.q = up e M.q
  l : N.l = M.l
  mem {a} : a ∈ M.ring → up e a ∈ N.ring
  keeps {T X} : T.Countable → Disjoint (M.sites ∪ M.spare) T → (∀ a ∈ off M.ring T, Keeps (up e a) X) → ∀ a ∈ off N.ring T, Keeps a X

structure Paired (M : Kron L ι) (η γ : ℝ) (U : Set Site) (P Y : L.Sub Unit) (n : ℕ) (Z Z' : L.Sub Unit) (D D' : ℕ → L.Sub Unit) : Prop where
  chain : ∃ T : Set Site, T.Countable ∧ Disjoint (M.sites ∪ M.spare) T ∧ M.IsChain T n D ∧ M.IsChain T n D'
  left : On (M.sites ∪ M.spare ∪ U)ᶜ Z
  right : ∃ V, IsModuleOn M V Y ∧ On (M.sites ∪ M.spare ∪ V)ᶜ Z'
  pos : 0 < rk Z
  rk_eq : rk Z' = rk Z
  short : (n + 1) * γ ≤ η
  tight (l) : (n + 1) * rise M (P ⊓ Z ⊓ D l) ≤ η * rk Z
  tight' (l) : (n + 1) * rise M (Y ⊓ Z' ⊓ D' l) ≤ η * rk Z
  relates : ∃ R, Relates (n := n) M.letter (η * rk Z) (P ⊓ Z ⊓ D ·) (Y ⊓ Z' ⊓ D' ·) R

namespace Decides

variable {M : Kron k ι} {e : SitedFieldEmbedding k L} {N : Kron L ι} (h : Decides M e N)
include h

theorem tilt (X) : M.tilt e X = rise N X := by rw [rise, h.p, h.q, h.l]; rfl

theorem isModuleOn {X} (c : U.Countable) (d : Disjoint (M.sites ∪ M.spare) U) (k : ∀ a ∈ off M.ring U, Keeps (up e a) X) : IsModuleOn N U X :=
  ⟨c, by rwa [h.sites, h.spare], h.keeps c d k⟩

theorem isModule {X} : IsModule M X → IsModule N (e X) | ⟨T, c, d, k⟩ => ⟨T, h.isModuleOn c d fun a m => (k a m).up e⟩

theorem of_isModuleOn {X} (x : IsModuleOn N U X) : Disjoint (M.sites ∪ M.spare) U ∧ On (M.sites ∪ U) X ∧ ∀ a ∈ off M.ring U, Keeps (up e a) X :=
  ⟨h.sites ▸ h.spare ▸ x.disjoint, h.sites ▸ x.lies, fun _ m => x.keeps _ ⟨h.mem m.1, (up e).lies_iff.2 m.2⟩⟩

end Decides

theorem relates_of_map {W V : Lin} [Ranked W] [Ranked V] (f : Emb W V) {a : ι → Op W} {X X' : ℕ → W.Sub Unit} {R}
    (h : Relates (n := n) (fun i => (a i).map f.toHom) η (f <| X ·) (f <| X' ·) (f R)) : Relates a η X X' R := by
  have e {κ : Type} [Finite κ] {A B : W.Sub κ} (h : exc (f A) (f B) ≤ η) := (f.excess_hom_eq A B).ge.trans h
  refine ⟨f.le_iff.1 ?_, f.le_iff.1 ?_, e ?_, e ?_, e ?_, e ?_, fun i => ⟨kept (a i).graph R, e ?_, fun _ => mem_kept.1⟩⟩ <;>
    simp only [map_box, Hom.map_map, Hom.map_comap, Lin.Sub.prod, Hom.map_inf, map_kept]
  exacts [h.low, h.high, h.total, h.onto, h.injective, h.single, Op.graph_map f.toHom (a i) ▸ h.exc_kept_graph_le_of_relates i]

theorem exists_rational_spectator (i : SitedFieldEmbedding L Ω) (c : S.Countable) {Z : Ω.Sub Unit} (o : On Sᶜ Z) :
    ∃ T ⊆ Sᶜ, T.Countable ∧ ∃ (θ : (Op Ω)ˣ) (X : _), Lies T θ.1 ∧ On T X ∧ Op.turnEmb θ.isUnit (i X) = Z := by
  obtain ⟨p, idem, rfl, l⟩ := exists_idem_off c o
  obtain ⟨q, idem', l', rank⟩ := exists_fraction L (norm_nonneg p) (rank_le_one p) c
  obtain ⟨θ, u, e⟩ := exists_conjugate (f := up i q) idem (by rw [← map_mul, idem']) (by simp [rank])
  obtain ⟨g, fix, far⟩ := (lies_prod.2 ⟨l, (up i).lies_iff.2 l'⟩ : Lies _ (p, up i q)).exists_copy c (Nominal.lies θ)
  obtain ⟨T, sub, t, l⟩ := (lies_prod.2 ⟨far, l'⟩ : Lies _ (g • θ, q)).exists_countable
  have v : IsUnit (g • θ) := u.map (MulSemiringAction.toRingHom _ _ g)
  refine ⟨T, sub, t, v.unit, _, (lies_prod.1 l).1, on_range (lies_prod.1 l).2, ?_⟩
  replace e := congrArg (g • ·) e
  simp only [smul_mul', show g • p = p from congrArg Prod.fst fix, show g • up i q = _ from congrArg Prod.snd fix] at e
  have eq X : Op.turnEmb v.unit.isUnit X = img (g • θ) X := by ext; simp [-Op.graph_smul, Op.mem_turn_graph, exists_unit_fun, unit_fun_eq]
  rw [eq, ← range_ofFEmb, img_range, ← e, ← img_range, Op.range_eq_top.2 (Op.isUnit_iff_bijective.1 v).2, img_top]

theorem exists_paired_shallow_submodule (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] (pos : 0 < η) :
    ∃ γ > 0, ∀ ζ > 0, ∃ c, ∀ {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] (_ : Emb k₀ k) {e : SitedFieldEmbedding k L},
      AlgClosedIn e.range ⊤ → ∀ {M : Kron k ι} {N U P}, Decides M e N → (∀ X, IsModule N X → -γ ≤ rise N X) → rise N ⊤ ≤ γ → IsModuleOn N U P → rise N P ≤ γ →
      ∃ Y, M.Shallow c ζ Y ∧ rise N (e Y) ≤ rise N P + ζ ∧ ∃ n Z Z' D D', Paired N η γ U P (e Y) n Z Z' D D' := by
  obtain ⟨γ, γ0, H⟩ := exists_true_steps k₀ ι pos
  refine ⟨γ, γ0, fun ζ ζ0 => (H ζ ζ0.le).imp fun c H k L _ _ _ _ _ _ hard e alg M N U P h semi top mod tight => ?_⟩
  obtain ⟨A, Ω, _, _, _, _, _, _, a, j, i, 𝓕, closed, square, means⟩ := exists_means alg
  obtain ⟨dU, oP, kP⟩ := h.of_isModuleOn mod
  have cU := mod.countable; have d₀ := M.disjoint
  let E := (M.extend a).enlarge cU Set.countable_empty (show Disjoint (M.sites ∪ U) (M.spare ∪ ∅) by clear * - d₀ dU; grind)
  have mem {T b} (m : b ∈ off M.ring (U ∪ T)) : up a b ∈ off E.ring T :=
    have l := (up a).lies_iff.2 m.2
    ⟨⟨Subring.subset_closure (.inl ⟨b, m.1, rfl⟩), l.mono fun _ n => .inr (n ∘ .inl)⟩, l.mono fun _ n => n ∘ .inr⟩
  have tilt X : E.tilt j X = N.tilt i X := by simp only [Kron.tilt, h.p, h.q, h.l, ← up_square square]; rfl
  obtain ⟨T, Y, n, D, D', Z, Z', cT, (dT : Disjoint (M.sites ∪ U ∪ (M.spare ∪ ∅)) T), twin, (oY : On (M.sites ∪ U ∪ T) Y), kY, low, ch, ch', oZ, oZ', ⟨S, sY, sZ⟩,
    zp, zz, short, steps, steps', iso⟩ := H (a.toEmb.comp hard) j closed E (i P) (fun X x => le_of_forall_pos_le_add fun ε p => by
      have comp b : up (j.comp a) b = up j (up a b) := Op.graph_inj.1 (by simp)
      obtain ⟨_, H⟩ := exists_shallow ι p
      obtain ⟨Y, y, -, le, -⟩ := H (j := j.comp a) (M := M) ⟨U, cU, dU, x.lies, fun b m =>
        (congrArg (Keeps · _) (comp b)).mpr (x.keeps (mem (T := ∅) (by rwa [Set.union_empty])).1)⟩
      have := semi _ (h.isModule y)
      rw [← h.tilt, tilt_eq_rise] at this
      simp only [Kron.tilt, comp] at le
      exact this.trans le) (by rwa [tilt, show (⊤ : Ω.Sub Unit) = i ⊤ by simp, tilt_eq_rise])
    ⟨i.on oP, fun m => keeps_extend cU (dU.mono_left Set.subset_union_left) (i.on oP) (fun b m => up_square square b ▸ (kP b m).up i) _
      ⟨m.1, Lies.mono (S := M.sites ∪ Uᶜ) m.2 (by clear * - dU; grind)⟩⟩ (by rwa [tilt, tilt_eq_rise])
  clear H
  have cS := M.countable.union M.spare_countable
  obtain ⟨W, dW, cW, θ, Z₀, lθ, o₀, eq⟩ := exists_rational_spectator i ((cS.union cU).union (cT.mono (Set.inter_subset_left (t := S))))
    (On.mono (On.inter oZ' sZ) (by clear * - dT; grind))
  replace oY : On (M.sites ∪ (U ∪ T ∩ S)) (j Y) := j.on (On.mono (On.inter oY sY) (by clear * -; grind))
  have keeps {X} (x : ∀ b ∈ off E.ring T, Keeps b X) b (m : b ∈ off M.ring (U ∪ T)) := (x (up a b) (mem m)).up j
  have letter x : M.letter x ∈ off M.ring (U ∪ T) := ⟨M.letter_mem x, (M.letter_lies x).mono (by clear * - dU dT; grind)⟩
  have spectator {Z : Ω.Sub Unit} (o : On T Z) x := keeps_of_lies o ((up j).lies_iff.2 (mem (letter x)).2)
  obtain ⟨R, rel⟩ := iso.relates (fun x l => ((up_square square _ ▸ (kP _ ⟨M.letter_mem x, (M.letter_lies x).mono dU.subset_compl_right⟩).up i :
    Keeps (up j (up a (M.letter x))) _).inf (spectator oZ x)).inf (keeps (ch.keeps l) _ (letter x)))
    fun x l => ((keeps kY _ (letter x)).inf (spectator oZ' x)).inf (keeps (ch'.keeps l) _ (letter x))
  obtain ⟨X, built, near⟩ := twin.2 ζ0
  have dom {κ : Type} [Finite κ] (X : Ω.Sub κ) : ∀ᶠ φ in 𝓕, ∃ Y, (φ.twist cW lθ).inc Y = X := (means.dom (kept θ.1.graph X)).mono fun φ => .imp fun Y y =>
    (congrArg (Op.turnEmb θ.isUnit ·) y).trans (by simp [Op.turn_eq_iff θ.isUnit])
  have chain {D} (ch : E.IsChain T n D) : ∀ᶠ φ in 𝓕, ∀ l, ∃ Y, (φ.twist cW lθ).inc Y = j (D l) :=
    ((Finset.Iic n).eventually_all.2 fun l _ => dom (j (D l))).mono fun φ h l => (le_total l n).elim (fun b => h l (by simpa)) fun b => by
      rw [ch.last b, ← ch.last le_rfl]; exact h n (by simp)
  have := means.neBot
  obtain ⟨φ, ⟨X₀, X', x₀, x', built⟩, ⟨Y₀, y₀⟩, rational, far, rest⟩ := ((means.built square (built.mono fun _ m => m.1)).and <| (means.dom (j Y)).and <|
    means.rational.and <| (means.far ((cS.union cU).union cW)).and <| (dom Z).and <| (dom R).and <| (chain ch).and (chain ch')).exists
  obtain ⟨Y', y'⟩ := e.range_apply.1 (rational (y₀ ▸ j.range_self Y))
  refine ⟨Y', ⟨X', built, by rwa [← e.dist_eq, y', ← x', Emb.dist_eq, ← φ.inc.dist_eq, x₀, y₀, Emb.dist_eq]⟩, ?_⟩
  obtain ⟨Z₂, z₂, rfl⟩ := φ.fix (On.mono o₀ (by clear * - far; grind))
  have lies : On (M.sites ∪ (U ∪ T ∩ S ∪ φ.U)) (φ.av Y₀) := Set.union_assoc .. ▸ φ.lies (y₀ ▸ oY)
  let ψ := φ.twist cW lθ
  replace z₂ : ψ.inc Z₂ = Z' := (congrArg (Op.turnEmb θ.isUnit ·) z₂).trans eq
  replace y₀ : ψ.inc Y₀ = j Y := (congrArg (Op.turnEmb θ.isUnit ·) y₀).trans (Direct.turn_of_off lθ (On.mono oY (by clear * - dW; grind)))
  obtain ⟨⟨Z₁, z₁ : ψ.inc Z₁ = Z⟩, ⟨R₀, r₀ : ψ.inc R₀ = R⟩, d, d'⟩ := rest
  choose C (d : ∀ l, ψ.inc (C l) = _) using d
  choose C' (d' : ∀ l, ψ.inc (C' l) = _) using d'
  have away {b : Op L} (l : Lies (N.sites ∪ N.spare) b) : Lies (φ.U ∪ W)ᶜ b := l.mono (by rw [h.sites, h.spare]; clear * - far dW; grind)
  have same (X : φ.W.Sub Unit) : rise N (φ.av X) = E.tilt j (ψ.inc X) := by
    rw [tilt, Kron.tilt, ← ψ.rk_img (away (Lies.mono N.q_mem.2 Set.subset_union_left)), ← ψ.rk_img (away (Lies.mono N.p_mem.2 Set.subset_union_left))]; rfl
  have module {X X₀} (x : ∀ b ∈ off E.ring T, Keeps b X) (q : ψ.inc X₀ = j X) : IsModuleOn N (U ∪ T ∪ (φ.U ∪ W)) (φ.av X₀) :=
    h.isModuleOn ((cU.union cT).union ψ.countable) (by clear * - far dW dU dT; grind) fun b m => ψ.keeps ((up e).lies_iff.2 (m.2.mono fun _ n => n ∘ .inr))
      (by rw [q, ← up_square square]; exact keeps x b ⟨m.1, m.2.mono fun _ n => n ∘ .inl⟩)
  replace chain {D} {C : ℕ → φ.W.Sub Unit} (ch : E.IsChain T n D) (d : ∀ l, ψ.inc (C l) = j (D l)) : N.IsChain (U ∪ T ∪ (φ.U ∪ W)) n (φ.av <| C ·) :=
    ⟨fun _ _ l => φ.av.mono (ψ.inc.le_iff.1 (by rw [d, d]; exact j.mono (ch.mono l))),
      by simp [show C 0 = ⊥ from ψ.inc.eq_iff.1 (by rw [d, ch.zero, Lax.map_bot, Lax.map_bot])],
      fun {l} b => by simp [show C l = ⊤ from ψ.inc.eq_iff.1 (by rw [d, ch.last b, Lax.map_top, Lax.map_top])],
      fun l => (module (ch.keeps l) (d l)).lies, fun l => (module (ch.keeps l) (d l)).keeps⟩
  have y := module kY y₀
  have rank : rk (φ.av Z₁) = rk Z := by rw [← z₁, Emb.rk_eq, Emb.rk_eq]
  obtain ⟨P₀, p₀, (rfl : φ.av P₀ = P)⟩ := ψ.fix (On.mono oP (show _ ⊆ (φ.U ∪ W)ᶜ by clear * - far dW; grind))
  choose b p q using fun x => ψ.fix_op (away (N.letter_lies x))
  rw [y']
  refine ⟨by rwa [same, same, y₀, p₀], n, φ.av Z₁, φ.av Z₂, _, _, ⟨_, y.countable, y.disjoint, chain ch d, chain ch' d'⟩, ?_, ⟨U ∪ T ∩ S ∪ φ.U, ?_, ?_⟩, rank ▸ zp,
    by rw [rank, ← zz, ← z₂, Emb.rk_eq, Emb.rk_eq], short, fun l => ?_, fun l => ?_, φ.av R₀, ?_⟩
  · exact On.mono (S := T ∪ (φ.U ∪ W)) (ψ.lies (z₁ ▸ oZ)) (by rw [h.sites, h.spare]; clear * - far dW dT; grind)
  · have c := (cU.union (cT.mono (Set.inter_subset_left (t := S)))).union φ.countable
    exact ⟨c, y.disjoint.mono_right (by clear * -; grind), fun b m => keeps_up_iff.1 (keeps_of_on (j := i) y.countable c
      (y.disjoint.mono_left Set.subset_union_left) (fun b m => (y.keeps b m).up i) (i.on (h.sites ▸ lies)) b m)⟩
  · exact On.mono o₀ (by rw [h.sites, h.spare]; clear * - far dW; grind)
  · rw [← Hom.map_inf, ← Hom.map_inf, same, Hom.map_inf, Hom.map_inf, p₀, z₁, d, rank]; exact steps l
  · rw [← Hom.map_inf, ← Hom.map_inf, same, Hom.map_inf, Hom.map_inf, y₀, z₂, d', rank]; exact steps' l
  have := (relates_of_map ψ.inc (a := b) (X := (P₀ ⊓ Z₁ ⊓ C ·)) (X' := (Y₀ ⊓ Z₂ ⊓ C' ·)) (R := R₀) (η := η * rk Z)
    (by simp only [Hom.map_inf, p₀, z₁, d, y₀, z₂, d', r₀, p, h.letter, ← up_square square]; exact rel)).map ψ.av
  simp only [q, Hom.map_inf] at this
  rwa [rank]

end FormsAsCovers.Summit.Closed
