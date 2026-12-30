import Gln.GaussianModel.Foundations.LargeExtensions.Chains
import Gln.GaussianModel.Foundations.Ultralimits.SiteAction
import Gln.GaussianModel.Foundations.Limit.Swaps

noncomputable section
namespace GaussianFoundations.Large
open Lin.Sub
variable {L K N : Lin} {ι κ : Type} [Finite ι] [Finite κ]

structure PartialClassEmbedding (N : Lin) [World N] where
  dom : Class N
  emb : PartialRankEmbedding dom N
  ht_le {ι : Type} [Finite ι] {Y : N.Sub ι} : dom Y → Bdl Y → Bdl (emb Y) ∧ ht (emb Y) ≤ ht Y
  on {ι : Type} [Finite ι] {Y : N.Sub ι} {S} : dom Y → On S Y → On S (emb Y)

structure Part [World K] [World N] (χ : Ext K N) where
  P : Class N
  closed : P.Closed
  perm_mem {ι : Type} [Finite ι] (g) {X : N.Sub ι} : P X → P (perm g X)
  Q : Submodule ℝ K.Div
  sup_mem {D E} : D ∈ Q → E ∈ Q → D ⊔ E ∈ Q
  copy {ι κ : Type} [Finite ι] [Finite κ] {X X' : N.Sub ι} {D : ι → K.Div} (Y : N.Sub κ) : P X → P X' → (∀ i, D i ∈ Q) →
    ∃ c : PartialClassEmbedding N, (c.dom X ∧ c.emb X = X) ∧ (c.dom X' ∧ c.emb X' = X') ∧ c.dom Y ∧ P (c.emb Y) ∧
      ∀ Z, c.dom Z → vol (fun i => χ.div (D i)) (c.emb Z) = vol (fun i => χ.div (D i)) Z

theorem isPacking_iff [Ranked L] [Ranked N] {P : Class L} (φ : PartialRankEmbedding P N) {Φ : L.Sub (ι ⊕ Unit)} (d : P Φ) [Nonempty ι] :
    IsPacking (φ Φ) ↔ IsPacking Φ := by
  have e {L : Lin} (Φ : L.Sub (ι ⊕ Unit)) : IsPacking Φ ↔ Φ.map .fst = ((Φ.map .fst).comap (.pull fun _ => ())).pow ι ∧
      Φ.map .snd = ⊤ ∧ Φ ⊓ ker .fst = ⊥ ∧ Φ ⊓ ker .snd = ⊥ :=
    ⟨fun ⟨⟨Q, h⟩, a, b, c⟩ => ⟨by rw [h]; ext; simp, a, b, c⟩, fun ⟨h, a, b, c⟩ => ⟨⟨_, h⟩, a, b, c⟩⟩
  rw [e, e]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)) <;> rw [← φ.eq_iff (by in_class) (by in_class)] <;> simp (disch := in_class) [-PartialRankEmbedding.eq_iff]

theorem carries_iff [Ranked L] [Ranked N] {P : Class L} (φ : PartialRankEmbedding P N) {G} {X Y : L.Sub ι} (d : P G) (x : P X) (y : P Y) :
    Limit.Carries (φ G) (φ X) (φ Y) ↔ Limit.Carries G X Y := by
  have e {L : Lin} G (X Y : L.Sub ι) : Limit.Carries G X Y ↔ G.map .fst = ⊤ ∧ G.map .snd = ⊤ ∧ G ⊓ ker .fst = ⊥ ∧ G ⊓ ker .snd = ⊥ ∧
      Limit.each ι G ⊓ X.comap .fst = Limit.each ι G ⊓ Y.comap .snd :=
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
  simp only [e, Limit.each]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))) <;> rw [← φ.eq_iff (by in_class) (by in_class)] <;>
    simp (disch := (intros; in_class)) [-PartialRankEmbedding.eq_iff]

namespace Part
variable [World K] [World N] {χ : Ext K N} (A : Part χ)

def lin : Lin := A.P.lin

instance : Tensor A.lin := A.P.linTensor A.perm_mem
instance : Complete A.lin := A.P.complete_lin A.closed

def up : Emb A.lin N := A.P.emb

theorem up_mem (X : A.lin.Sub ι) : A.P (A.up X) := A.P.incl_mem X
theorem exists_up {X : N.Sub ι} (h : A.P X) : ∃ Y, A.up Y = X := ⟨A.P.toLin X h, rfl⟩
@[simp] theorem up_perm (g) (X : A.lin.Sub ι) : A.up (perm g X) = perm g (A.up X) := rfl
theorem on_up {S} {X : A.lin.Sub ι} : On S (A.up X) ↔ On S X := A.P.on_incl A.perm_mem

def divisors : Divisors where
  P := (Degrees.divisors K).P
  group := A.Q.map (Submodule.subtype _)
  sup_mem := by rintro _ _ ⟨D, d, rfl⟩ ⟨E, e, rfl⟩; exact ⟨_, A.sup_mem d e, rfl⟩
  degree := ddeg ∘ₗ Submodule.inclusion (Submodule.map_subtype_le ..)
  degree_nonneg _ h := (Degrees.divisors K).degree_nonneg _ h

def incl : A.divisors.group →ₗ[ℝ] K.Div := Submodule.inclusion (Submodule.map_subtype_le ..)
def div : A.divisors.group →ₗ[ℝ] N.Div := χ.div ∘ₗ A.incl

theorem div_mem (D) : A.incl D ∈ A.Q := by obtain ⟨_, D, h, rfl⟩ := D; exact h

omit [Finite ι] [Finite κ] in
theorem div_elim (D : ι → _) (E : κ → _) : (fun i => A.div (Sum.elim D E i)) = Sum.elim (fun i => A.div (D i)) fun k => A.div (E k) :=
  Sum.comp_elim ..

instance : Degrees A.lin where
  divisors := A.divisors
  Bdl := Bdl.preimage A.up.toHom
  ht X := ht (A.up X)
  vol D X := vol (fun i => A.div (D i)) (A.up X)
  dense := Metric.dense_iff.2 fun X ε p => by
    obtain ⟨Y, b, l⟩ := Degrees.dense.exists_dist_lt (A.up X) p
    obtain ⟨c, x, -, y, m, -⟩ := A.copy Y (A.up_mem X) (A.up_mem X) fun _ => zero_mem _
    obtain ⟨Z, e⟩ := A.exists_up m
    exact ⟨Z, by rwa [Metric.mem_ball', ← A.up.dist_eq, e, ← x.2, c.emb.dist_eq x.1 y], show Bdl (A.up Z) from e ▸ (c.ht_le y b).1⟩
  closed c := (Degrees.closed c).preimage A.up.continuous
  ht_nonneg h := ht_nonneg h
  ht_top := by simp
  ht_prod h h' := by simpa using ht_prod h h'
  continuous_vol _ := (continuous_vol _).comp A.up.continuous
  vol_zero _ := by simp
  vol_bot _ := by simpa using Degrees.vol_bot _
  vol_add D E X := by simp only [map_add, Degrees.vol_add]; congr 2; exact χ.divisorDegree_div _
  vol_prod D E X Y := by rw [div_elim, Lax.map_prod, vol_prod]
  vol_diagonal D E := by rw [div_elim, Hom.map_comap, Lax.map_bot]; exact (Degrees.vol_diagonal ..).trans (χ.div_inf .. ▸ χ.divisorDegree_div (A.incl D ⊓ A.incl E))
  exact {_ _ _ _ f D E X} i h := by
    simpa using Degrees.exact (L := N) (D := fun i => A.div (D i)) (E := fun i => A.div (E i)) (fun k x z => i k x fun j l => z j (χ.div_mono l)) h

instance : Invariant A.lin := ⟨fun g X => Invariant.bdl_perm (X := A.up X) g, fun g X => ht_perm (X := A.up X) g, fun g _ X => vol_perm g _ (A.up X)⟩

theorem deg_eq (D : ι → A.lin.Div) (X : A.lin.Sub ι) : deg D X = deg (fun i => A.div (D i)) (A.up X) := rfl

def ext' : Ext A.lin N := ⟨A.up, .rfl, fun _ => rfl, A.div, fun D E => χ.div_sup (A.incl D) (A.incl E), fun _ => χ.divisorDegree_div _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem keeps : A.ext'.Keeps := fun ι _ D w a m R' R _ h Y b => by
  obtain ⟨c, x', x, y, m, v⟩ := A.copy Y (A.up_mem R') (A.up_mem R) fun i => A.div_mem (D i)
  obtain ⟨Z, e⟩ := A.exists_up m
  have := h Z (show Bdl (A.up Z) from e ▸ (c.ht_le y b).1)
  rw [deg_eq, ← A.up.rk_eq, ← A.up.excess_hom_eq, ← A.up.excess_hom_eq, e, ← x.2, ← x'.2, c.emb.rk_eq y, c.emb.exc_apply_apply y x.1, c.emb.exc_apply_apply x'.1 y] at this
  exact (add_le_add (sub_le_sub (v Y y).ge (c.ht_le y b).2) le_rfl).trans this

theorem slopesLe_up {D : ι → A.lin.Div} {X' X : A.lin.Sub ι} {a} (b' : Bdl X') (b : Bdl X) (l : X' ≤ X) (h : SlopesLe D X' X a) :
    SlopesLe (fun i => A.div (D i)) (A.up X') (A.up X) a := fun Y y k k' => by
  have : deg (fun i => A.div (D i)) Y + -a * rk Y ≤ deg D X' - a * rk X' :=
    Ext.Keeps.slopes (φ := A.ext') A.keeps (D := D) (Y' := X') (Y := X) b' b l (fun Z z k k' => by linarith [h Z z k k']) Y y k k'
  rw [← deg_eq, A.up.rk_eq]; linarith

theorem neutral_of_copy {c : PartialClassEmbedding N} {Y : N.Sub ι} {Z} (e : A.up Z = c.emb Y) (d : c.dom Y) (n : Neutral Y) : Neutral Z :=
  show Neutral (A.up Z) from e ▸ neutral_iff_le.2 (n.2 ▸ c.ht_le d n.1)

theorem up_tens (X : A.lin.Sub ι) (Y : A.lin.Sub κ) : A.up (X.tens Y) = (A.up X).tens (A.up Y) := by simp [tens]

instance : World A.lin where
  exists_packing ι _ _ := by
    obtain ⟨Φ, p, n⟩ := World.exists_packing (L := N) ι
    obtain ⟨c, -, -, d, m, -⟩ := A.copy (ι := ι) Φ A.P.top A.P.top fun _ => zero_mem _
    obtain ⟨Z, e⟩ := A.exists_up m
    exact ⟨Z, (isPacking_iff (A.up.toPartialRankEmbedding ⊤) trivial).1 (by rwa [Emb.toPEmb_apply, e, isPacking_iff _ d]), A.neutral_of_copy e d n⟩
  deg_tens D E _ X Y x y b b' := by
    simp only [deg_eq, up_tens, map_add]; exact World.deg_tens (fun i => A.div (D i)) (fun i => A.div (E i)) (A.on_up.2 x) (A.on_up.2 y) b b'
  slopes_tens D E _ X' X Y' Y x' x y' y b' b c' c l l' := by
    obtain ⟨e, s⟩ := World.slopes_tens (fun i => A.div (D i)) (fun i => A.div (E i)) (A.on_up.2 x') (A.on_up.2 x) (A.on_up.2 y') (A.on_up.2 y) b' b c' c l l'
    simp only [← up_tens, ← Hom.map_sup] at e s
    exact ⟨by simpa only [deg_eq, map_add] using e, fun _ _ h k Z z low high => by
      simpa only [deg_eq, map_add, Emb.rk_eq] using s _ _ (A.slopesLe_up b' b l h) (A.slopesLe_up c' c l' k) (A.up Z) z low high⟩

theorem hasSwaps (s : (Neutral : Class N).HasSwaps) : (Neutral : Class A.lin).HasSwaps := fun g R r f ι _ X ε p => by
  obtain ⟨θ, G, Y, n, o, h, h', l⟩ := s g R r f (A.up X) ε p
  obtain ⟨c, x, x', d, m, -⟩ := A.copy (G.prod Y) (A.up_mem X) (A.up_mem (perm g X)) fun _ => zero_mem _
  have key {κ : Type} [Finite κ] f (Z : N.Sub κ) (e : (G.prod Y).comap f = Z) : c.dom Z ∧ ∃ Z', A.up Z' = c.emb Z :=
    e ▸ ⟨c.dom.comap d, A.exists_up (c.emb.map_comap f d ▸ A.P.comap m)⟩
  obtain ⟨d, G', e⟩ := key .inl G (by ext; simp)
  obtain ⟨y, Y', e'⟩ := key .inr Y (by ext; simp)
  have : Limit.Carries (A.up G') (A.up X) (A.up Y') := by rw [e, e', ← x.2, carries_iff _ d x.1 y]; exact Limit.carries_iff.2 ⟨θ, h, h'⟩
  obtain ⟨θ, h, h'⟩ := Limit.carries_iff.1 ((carries_iff (A.up.toPartialRankEmbedding ⊤) trivial trivial trivial).1 this)
  exact ⟨θ, G', Y', A.neutral_of_copy e d n, A.on_up.1 (e ▸ c.on d o), h, h',
    by rwa [← A.up.dist_eq, e', ← x'.2, c.emb.dist_eq y x'.1]⟩

theorem exists_ext [World L] (A : Part (.id N)) (φ : Ext L N) (k : φ.Keeps) (p : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), A.P (φ X)) (q : ∀ D, φ.div D ∈ A.Q) :
    ∃ ψ : Ext L A.lin, ψ.Keeps ∧ (∀ (ι : Type) [Finite ι] (X : L.Sub ι), A.up (ψ X) = φ X) ∧ ∀ D, A.div (ψ.div D) = φ.div D := by
  let F {ι : Type} [Finite ι] (X : L.Sub ι) : A.lin.Sub ι := A.P.toLin _ (p ι X)
  exact ⟨⟨⟨.mk' F (fun X Y => A.up.eq_iff.1 (φ.map_inf X Y)) (fun f X => A.up.eq_iff.1 (φ.map_map f X))
    fun f X => A.up.eq_iff.1 (φ.map_comap f X), φ.rk_eq⟩, φ.bdl_iff, φ.ht_eq, (Submodule.subtype _ ∘ₗ φ.div).codRestrict _ fun D => ⟨_, q D, rfl⟩,
    fun D E => Subtype.ext (congrArg Subtype.val (φ.div_sup D E) :), φ.divisorDegree_div, φ.vol_eq, fun g X => A.up.eq_iff.1 (φ.map_perm g X)⟩,
    fun _ _ _ _ _ _ _ _ a h => bound_of_ext A.ext' (k a h), fun _ _ _ => rfl, fun _ => rfl⟩

end Part
end GaussianFoundations.Large
