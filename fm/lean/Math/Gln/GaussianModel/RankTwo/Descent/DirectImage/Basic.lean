import Gln.GaussianModel.RankTwo.Descent.DirectImage.Defs
import Gln.GaussianModel.RankTwo.Descent.DirectImage.SectionCount
import Gln.GaussianModel.RankTwo.Descent.Modules.Basic
import Gln.GaussianModel.RankTwo.BaseChange.Values.FlatSystems

noncomputable section
namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls
set_option linter.unusedSectionVars false

theorem avoids_emb {L L' : Lin} [Sited L] [Sited L'] {ι : Type} [Finite ι] {u} {X : L.Sub ι} (σ : SitedFieldEmbedding L L') : Sites.Avoids u X → Sites.Avoids u (σ X) :=
  fun ⟨S, s, h⟩ => ⟨S, s, σ.on h⟩

syntax &"placed" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| placed [$ts,*]) => `(tactic| sites [$ts,*] using [← avoids_emb])
  | `(tactic| placed) => `(tactic| sites using [← avoids_emb])

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} (f : SitedFieldEmbedding S.const.lin k)
  {N A A' B C : Ω.Sub Unit} {J J' : (Fun k).Sub Unit} {Λ δ δ' : ℝ} {T : Set Site}

variable (k) in
abbrev consts : SubField (Fun k) := (Fun.const k).range

def up : SitedFieldEmbedding Ω (Fun k) := (Fun.map f).comp S.toFun

theorem fn_eq (A : Ω.Sub Unit) : fn S f A = up f A := rfl

theorem up_incl (C : S.const.lin.Sub Unit) : up f (S.const.incl C) = Fun.const k (f C) := by simp [up]

theorem up_const (n : S.const N) : up f N = Fun.const k (f (S.const.toLin N)) := by rw [← up_incl, SubField.incl_toLin n]

theorem up_mem (n : S.const N) : consts k (up f N) := up_const f n ▸ SitedFieldEmbedding.range_self ..

theorem rawHull_up (n : S.const N) (l : 0 ≤ Λ) (A) : rawHull (consts k) Λ (up f N) (up f A) = rawHull S.const Λ N A := by
  rw [up_const f n, ← fn_eq, Fun.rawHull_map _ _ _ l, ← S.toFun_const n, ← S.surf.const_eq]
  exact S.toSurf.rawHull n trivial l

attribute [irreducible] up

def Obeys (Y : Presented k S) (f : SitedFieldEmbedding S.const.lin k) (J : (Fun k).Sub Unit) (A : Ω.Sub Unit) (δ : ℝ) : Prop :=
  ∃ J₀, Fun.const k J₀ = J ∧ ∀ M : Y.Meaning f, M.Takes J₀ A δ

variable {f} {Y : Presented k S}

namespace Obeys

theorem mono (h : Obeys Y f J A δ) (m : consts k J') (l : J' ≤ J) (e : δ ≤ δ') : Obeys Y f J' A δ' := by
  obtain ⟨J, rfl, h⟩ := h
  obtain ⟨J', rfl⟩ := (SitedFieldEmbedding.range_apply _).1 m
  exact ⟨_, rfl, fun M => M.mono_err (M.mono_left (h M) (by simpa using l)) e⟩

theorem mem (h : Obeys Y f J A δ) : consts k J := by obtain ⟨J, rfl, -⟩ := h; simp

theorem move (h : Obeys Y f J A δ) (o : On Y.sitesᶜ B) (e : δ + exc A B ≤ δ') : Obeys Y f J B δ' := h.imp fun _ h => ⟨h.1, fun M => M.mono (h.2 M) le_rfl o e⟩

theorem congr (h : Obeys Y f J A δ) (e : A = B) (l : δ ≤ δ') : Obeys Y f J B δ' := e ▸ h.mono h.mem le_rfl l

theorem sup (h : Obeys Y f J A δ) (h' : Obeys Y f J' A δ') : Obeys Y f (J ⊔ J') A (δ + δ') := by
  obtain ⟨J, rfl, h⟩ := h
  obtain ⟨J', rfl, h'⟩ := h'
  exact ⟨J ⊔ J', by simp, fun M => M.sup (h M) (h' M)⟩

theorem const (c : S.const C) (o : On Y.sitesᶜ C) (a : On Y.sitesᶜ A) : Obeys Y f (Fun.const k Y.source ⊓ up f C) A (exc C A) := by
  obtain ⟨C, rfl⟩ : ∃ X, S.const.incl X = C := ⟨_, SubField.incl_toLin c⟩
  exact ⟨_, by simp [up_incl], fun M => M.of_const (C := C) (by simpa using o) a⟩

theorem mul (h : Obeys Y f J A δ) (d : Disjoint Y.sites T) (j : On Tᶜ J) (a : On Tᶜ A) (m : S.const C) (c : On T C) (b : On T B) :
    Obeys Y f (J ⊓ up f C) (A ⊔ B) (δ * exc C B) := by
  obtain ⟨C, rfl⟩ : ∃ X, S.const.incl X = C := ⟨_, SubField.incl_toLin m⟩
  obtain ⟨J, rfl, h⟩ := h
  exact ⟨J ⊓ f C, by simp [up_incl], fun M => M.mul_sys (h M) d (by simpa using j) a (by simpa using c) b⟩

theorem spans (h : Obeys Y f J (A ⊔ B) δ) {M : Y.Meaning f} {U m} (s : M.SpansAt T A U Λ m) {G} (g : consts k G) (o : On (Y.sites ∪ T)ᶜ G)
    (b : On (Y.sites ∪ T)ᶜ B) : Y.unit * (m * (1 - rk A) * exc G (up f B) - Λ * δ) ≤ exc (Fun.const k Y.source ⊓ G) J := by
  obtain ⟨J, rfl, h⟩ := h
  obtain ⟨G, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 g
  rw [← fn_eq, ← Hom.map_inf, Emb.excess_hom_eq]
  exact (s _ B G J δ disjoint_compl_right b (by simpa using o) (h M)).trans (excess_mono₃ (by order) le_rfl)

end Obeys

theorem IsPadAt.over {t a ε O κ} (h : IsPadAt S t a ε O κ) : O.Over S.const ⊤ := by
  obtain ⟨B, b, rfl⟩ := h.box
  exact .prod fun i _ => b.over i

theorem IsEvenLe.over {z η V} (h : IsEvenLe S z η V) : V.Over S.const ⊤ := by
  obtain ⟨_, B, -, b, rfl⟩ := h
  exact .prod fun i _ => b.over i

namespace ThickenedDiagonal
variable {T₀ : Set Site} {t : Finset (Sys Ω)} {τ a' ε : ℝ} (D : ThickenedDiagonal S T₀ t τ a' ε) (l : Finset (Sys Ω))

abbrev ρ : ℝ := exc (D.N ⊓ D.N' l) (D.B l)

theorem const : S.const D.N := (Sys.over_sys.1 D.over).1
theorem const' : S.const (D.N' l) := (Sys.over_sys.1 (D.later l).over).1
theorem rank_pos : 0 < exc D.N D.A := (Sys.over_sys.1 D.over).2.2
theorem rank_pos' : 0 < exc (D.N' l) (D.A' l) := (Sys.over_sys.1 (D.later l).over).2.2

theorem ρ_mem : D.ρ l ∈ Set.Icc ((1 - ε) * (D.mass * D.κ' l * exc D.N D.A * exc (D.N' l) (D.A' l))) ((1 + ε) * (D.mass * D.κ' l * exc D.N D.A * exc (D.N' l) (D.A' l))) :=
  have p := mul_pos (mul_pos (mul_pos D.mass_pos (D.later l).pos) D.rank_pos) (D.rank_pos' l)
  ⟨(le_div_iff₀ p).1 (D.unit l).1, (div_le_iff₀ p).1 (D.unit l).2⟩

theorem facts : Disjoint T₀ D.T ∧ Disjoint (T₀ ∪ D.T) D.T' ∧ On D.T D.N ∧ On D.T D.A ∧ On D.T' (D.N' l) ∧ On D.T' (D.A' l) ∧ On (D.T ∪ D.T') (D.B l) :=
  ⟨D.off, D.off', D.on_N, D.on_A, D.on_N' l, D.on_A' l, D.on_B l⟩

def Rel (Y : Presented k S) (f : SitedFieldEmbedding S.const.lin k) (K : (Fun k).Sub Unit) (A : Ω.Sub Unit) (δ : ℝ) : Prop :=
  ∀ l, Obeys Y f (K ⊓ up f (D.N' l)) (D.B l ⊔ A) (δ * D.ρ l)

variable {D}

theorem Rel.mono (h : D.Rel Y f J A δ) (m : consts k J') (le : J' ≤ J) (e : δ ≤ δ') : D.Rel Y f J' A δ' :=
  fun l => (h l).mono (Class.inf _ m (up_mem f (D.const' l))) (inf_le_inf_right _ le) (mul_le_mul_of_nonneg_right e (exc_nonneg ..))

theorem Rel.sup (h : D.Rel Y f J A δ) (h' : D.Rel Y f J' A δ') (o : On D.T'ᶜ J) (o' : On D.T'ᶜ J') : D.Rel Y f (J ⊔ J') A (δ + δ') := fun l => by
  rw [Indep.sup_inf (by placed [D.on_N' l]) (by placed [D.on_N' l]), add_mul]
  exact (h l).sup (h' l)

theorem Rel.mul (h : D.Rel Y f J A δ) (d : Disjoint (Y.sites ∪ D.T ∪ D.T') T) (j : On Tᶜ J) (a : On Tᶜ A) (b : On T B) :
    D.Rel Y f J (A ⊔ B) (δ * (1 - rk B)) := fun l => by
  simpa [excess_of_ge₂, sup_assoc, mul_right_comm] using
    (h l).mul (T := T) (C := ⊤) (by placed) (by placed [D.on_N' l]) (by placed [D.on_B l]) (Class.top _) (by simp) b

theorem Rel.move (h : D.Rel Y f J A δ) (le : J ≤ up f D.N) (s : Y.sites ⊆ T₀) (a : On (Y.sites ∪ D.T ∪ D.T')ᶜ A) (b : On (Y.sites ∪ D.T ∪ D.T')ᶜ B) :
    D.Rel Y f J B (δ + exc A B) := fun l => by
  obtain ⟨_, _, _, _, _, _, _⟩ := D.facts l
  have c := Class.inf _ D.const (D.const' l)
  obtain ⟨C, e⟩ : ∃ X, S.const.incl X = D.N ⊓ D.N' l := ⟨_, SubField.incl_toLin c⟩
  have : Obeys Y f (J ⊓ up f (D.N' l)) ((D.B l ⊔ A) ⊓ (D.N ⊓ D.N' l)) (δ * D.ρ l) := (h l).imp fun K ⟨q, h⟩ => ⟨q, fun M =>
    e ▸ M.mono_left (M.inf_const (h M) (S.const.incl.on_iff.1 (by rw [e]; placed)))
      (le_inf le_rfl ((Fun.const k).le_iff.1 (by rw [← up_incl, e, q, Hom.map_inf]; order)))⟩
  refine this.move (by placed) ?_
  have := excess_kernel_inf_sup (S := (D.T ∪ D.T')ᶜ) (N := ⊤) (A := A) (A' := B) (M := D.N ⊓ D.N' l) (B := D.B l) (by simp) (by placed) (by placed) (by placed) (by placed)
  rw [inf_comm, sup_comm _ A, sup_comm _ B]
  simp only [top_inf_eq] at this
  rw [this, add_mul]

end ThickenedDiagonal
end RankTwoForms.Descent.Image
