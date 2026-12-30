import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.SubadditiveMeasures
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.GenericValue
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

namespace SteinbergRankThree.Surface
open Filter Topology GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {K K' : Lin} [Tensor K] [Complete K] [Tensor K'] [Complete K'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {ι κ : Type} [Finite ι] [Finite κ] {J : Type} {S : Surface K G P} {S' : Surface K' G P'} {w μ ν : ℝ} {α : Profile G} {Z : Set Site}

variable (S w α) in
inductive Built : ∀ {κ : Type} [Finite κ], (P → K.Sub κ) → ℝ → Prop
  | const {κ : Type} [Finite κ] (X : K.Sub κ) : Built (fun _ => X) 0
  | kernel {T} : S.Fits T α → T.width = w → Built (T.K · α) (T.unit * α.area)
  | mono {κ : Type} [Finite κ] {B : P → K.Sub κ} {μ ν} : Built B μ → μ ≤ ν → Built B ν
  | inf {κ : Type} [Finite κ] {A B : P → K.Sub κ} {μ ν} : Built A μ → Built B ν → Built (fun x => A x ⊓ B x) (μ + ν)
  | map {ι κ : Type} [Finite ι] [Finite κ] {B : P → K.Sub κ} {μ} : Built B μ → ∀ f : Mat κ ι, Built (fun x => (B x).map f) μ
  | comap {ι κ : Type} [Finite ι] [Finite κ] {B : P → K.Sub κ} {μ} : Built B μ → ∀ f : Mat ι κ, Built (fun x => (B x).comap f) μ
  | cut {κ : Type} [Finite κ] {B : P → K.Sub κ} {μ Z} {C : K.Sub Unit} : Built B μ → (∀ x, On Z (B x)) → On Zᶜ C →
    Built (fun x => B x ⊓ C.pow κ) (rk C * μ)
  | copy {κ : Type} [Finite κ] {B : P → K.Sub κ} {μ} : Built B μ → ∀ g, Built (fun x => perm g (B x)) μ

namespace Built
variable {A B : P → K.Sub κ}

theorem congr (h : S.Built w α A μ) (e : ∀ x, A x = B x) (l : μ ≤ ν) : S.Built w α B ν := funext e ▸ h.mono l

theorem nonneg (h : S.Built w α B μ) : 0 ≤ μ := by
  induction h with
  | kernel => exact mul_nonneg (Frame.unit_pos _).le α.area_nonneg
  | cut _ _ _ h => exact mul_nonneg (rk_nonneg _) h
  | _ => linarith

theorem eventually_on (h : S.Built w α B μ) : ∀ᶠ Z in Site.large, ∀ x, On Z (B x) := by
  induction h with
  | const X => exact (GaussianFoundations.eventually_on X).mono fun _ h _ => h
  | @kernel T => exact (Site.eventually_subset T.countable).mono fun _ h _ => On.mono (T.on_K ..) h
  | mono _ _ h => exact h
  | inf _ _ h k => filter_upwards [h, k] with Z h k x using Class.inf _ (h x) (k x)
  | map _ _ h => filter_upwards [h] with Z h x using Class.map _ (h x)
  | comap _ _ h => filter_upwards [h] with Z h x using Class.comap _ (h x)
  | @cut _ _ _ _ _ C _ _ _ h => filter_upwards [h, GaussianFoundations.eventually_on C] with Z h k x using Class.inf _ (h x) (Class.pow _ k)
  | copy _ g h =>
    obtain ⟨Z, z, h⟩ := Site.exists_large h
    exact (Site.eventually_subset (z.image g)).mono fun _ l x => On.mono (On.image (h x) g) l

theorem exists_value [IsRich K'] (h : S.Built w α B μ) {e : S.Ext S'} {v : S'.Var} (u : e.Under v) : ∃ A, e.HasValue v B A ∧
    ∀ (F : v.Gauge), ∀ θ ≥ 0, (∀ T ∈ v.frames, S'.Fits T α → T.width = w → F.IsBoundedOnFrames (T.K v.pt α) (θ * (T.unit * α.area))) → F.IsBoundedOnFrames A (θ * μ) := by
  induction h with
  | const X => exact ⟨_, u.hasValue X, fun F θ _ _ => (mul_zero θ).symm ▸ .const (u.const ⟨X, trivial, rfl⟩)⟩
  | kernel f l => exact ⟨_, u.hasValue_K f.mem α, fun F θ _ k => e.unit_eq f.mem ▸ k _ (u.frames f.mem) (e.fits f) ((e.width_eq f.mem).trans l)⟩
  | mono _ l h => exact h.imp fun _ h => ⟨h.1, fun F θ p k => (h.2 F θ p k).mono (by gcongr)⟩
  | inf _ _ h i =>
    obtain ⟨⟨_, a, h⟩, _, b, i⟩ := And.intro h i
    exact ⟨_, a.inf b, fun F θ p k => ((h F θ p k).inf (i F θ p k)).mono (mul_add ..).ge⟩
  | map _ f h => obtain ⟨_, a, h⟩ := h; exact ⟨_, a.map f, fun F θ p k => (h F θ p k).map f⟩
  | comap _ f h => obtain ⟨_, a, h⟩ := h; exact ⟨_, a.comap f, fun F θ p k => (h F θ p k).comap f⟩
  | copy _ g h => obtain ⟨_, a, h⟩ := h; exact ⟨_, a.copy g, fun F θ p k => (h F θ p k).copy g⟩
  | @cut κ _ _ _ Z C b z c h =>
    obtain ⟨A, a, h⟩ := h
    obtain ⟨U, n, o⟩ := Site.exists_large b.eventually_on
    have o := On.mono (a.on (n.mono Set.inter_subset_left) fun x => On.inter (o x) (z x)) Set.inter_subset_right
    exact ⟨_, a.inf (u.hasValue _), fun F θ p k => by
      simpa [mul_left_comm] using (h F θ p k).cut (u.const ⟨C, trivial, rfl⟩) (On.indep_compl o (e.emb.on c))⟩

theorem sup (h : S.Built w α A μ) (k : S.Built w α B ν) : S.Built w α (fun x => A x ⊔ B x) (μ + ν) :=
  (((h.comap .fst).inf (k.comap .snd)).map _).congr (fun _ => (Lin.Sub.sup_eq_map ..).symm) le_rfl

theorem finsetSup {B : J → P → K.Sub κ} {μ : J → ℝ} (h : ∀ a, S.Built w α (B a) (μ a)) (s : Finset J) :
    S.Built w α (fun x => s.sup (B · x)) (∑ a ∈ s, μ a) := by
  induction s using cons_induction with
  | empty => exact const ⊥
  | cons a s _ k => simpa using (h a).sup k

theorem finsetInf {B : J → P → K.Sub κ} {μ : J → ℝ} (h : ∀ a, S.Built w α (B a) (μ a)) (s : Finset J) :
    S.Built w α (fun x => s.inf (B · x)) (∑ a ∈ s, μ a) := by
  induction s using cons_induction with
  | empty => exact const ⊤
  | cons a s _ k => simpa using (h a).inf k

protected theorem pi [Fintype J] {B : J → P → K.Sub κ} {μ : J → ℝ} (h : ∀ a, S.Built w α (B a) (μ a)) :
    S.Built w α (fun x => Lin.Sub.pi (B · x)) (∑ a, μ a) :=
  (finsetInf (fun a => (h a).comap (.pull (a, ·))) univ).congr (fun _ => by ext; simp) le_rfl

protected theorem preimage (h : S.Built w α B μ) (f : K.Map ι κ) : S.Built w α (fun x => f.preimage (B x)) μ :=
  (((h.comap .snd).inf (const f.graph)).map .fst).congr (fun _ => rfl) (by simp)

protected theorem sorted {B : ℕ → P → K.Sub κ} (h : ∀ j, S.Built w α (B j) μ) (n r) : S.Built w α (fun x => sorted (B · x) n r) (3 ^ n * μ) := by
  have p := (h 0).nonneg
  induction n generalizing r with
  | zero => cases r <;> exact (const _).mono (by positivity)
  | succ n k =>
    obtain _ | r := r
    · exact (const _).mono (by positivity)
    · exact ((k _).sup ((k r).inf (h n))).mono (by rw [pow_succ]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := n)])

protected theorem mix [Fintype J] {B : J → P → K.Sub κ} (h : ∀ a, S.Built w α (B a) μ) (Q : Maass.Partition K J) :
    S.Built w α (fun x => Q.mix (B · x)) (Fintype.card J * μ) :=
  (finsetSup (fun a => (h a).inf (const _)) univ).mono (by simp)

theorem down {E : K.Sub Unit} (h : S.Built w α B μ) (c : Cancel Z ⊥ E) (o : ∀ x, On c.newᶜ (B x)) : S.Built w α (fun x => c.down (B x)) (μ / rk E) := by
  have k := h.cut o ((compl_compl c.new).symm ▸ c.on_Q)
  refine ((finsetInf (fun a : Fin c.n => k.comap (.pull (·, a))) univ).preimage (c.along κ)).congr (fun x => ?_) ?_
  · have q (y a) : (fun _ => c.ψ y a) ∈ c.Q := by
      have : c.ψ y ∈ (⊥ ⊔ E ⊓ c.Q).pow _ := (le_sup_left.trans c.range.le : c.ψ.range ≤ _) (by simp)
      simp at this; exact (this a).2
    ext; simp [c.mem_down, q]
  · have p := c.pos; have s := c.scale
    simp only [rk_bot, sub_zero] at p s
    rw [le_div_iff₀ p, sum_const, card_fin, nsmul_eq_mul]
    linear_combination μ * s

end Built
end SteinbergRankThree.Surface
