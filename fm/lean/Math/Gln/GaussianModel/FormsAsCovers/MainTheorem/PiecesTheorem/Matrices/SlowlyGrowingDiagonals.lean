import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.PolynomialMatrices

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Matrix
open Fintype (card)

local notation "I" => ℕ × ℕ × ℕ

variable {K F α β γ ι : Type} [OpField K] [OpField F] [Consts K F] [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] {v : ℝ × ℝ} {r s : ℝ}

def slow : Filter (I → ℕ) := countableGenerate (.range fun p : {p : ℕ → I → Prop // ∀ᶠ l in atTop, ∀ᶠ q in tripleUltrafilter, p l q} => {ℓ | ∀ᶠ q in tripleUltrafilter, p.1 (ℓ q) q})

instance : CountableInterFilter slow := inferInstanceAs (CountableInterFilter (countableGenerate _))

instance : slow.NeBot := forall_mem_nonempty_iff_neBot.1 fun U m => by
  obtain ⟨S, sub, c, l⟩ := mem_countableGenerate_iff.1 m
  have := c.to_subtype
  choose p e using fun s : S => sub s.2
  obtain ⟨ℓ, t⟩ := Free.exists_tendsto (l := tripleUltrafilter.1) (ℓ := ⨅ s, 𝓟 {f : S → Prop | f s}) (fun q l s => (p s).1 l q) fun V m => by
    obtain ⟨T, fin, sub⟩ := (hasBasis_iInf_principal_finite _).mem_iff.1 m
    obtain ⟨l, h⟩ := (fin.eventually_all.2 fun s _ => (p s).2).exists
    exact (fin.eventually_all.2 h).mono fun q h => ⟨l, sub (Set.mem_iInter₂.2 h)⟩
  exact ⟨ℓ, l fun s m => (e ⟨s, m⟩).subset (tendsto_principal.1 (tendsto_iInf.1 t ⟨s, m⟩) :)⟩

theorem eventually_slow {p : ℕ → I → Prop} (h : ∀ᶠ l in atTop, ∀ᶠ q in tripleUltrafilter, p l q) : ∀ᶠ ℓ in slow, ∀ᶠ q in tripleUltrafilter, p (ℓ q) q :=
  CountableGenerateSets.basic ⟨⟨p, h⟩, rfl⟩

theorem slow_le {f : ℕ → I → ℝ} {x : ℕ → ℝ} (h : ∀ l, Tendsto (f l) tripleUltrafilter (𝓝 (x l))) (k : ∀ᶠ l in atTop, x l ≤ r) :
    ∀ᶠ ℓ in slow, ∀ y, Tendsto (fun q => f (ℓ q) q) tripleUltrafilter (𝓝 y) → y ≤ r :=
  (eventually_countable_forall.2 fun s : {s : ℚ // r < s} => eventually_slow (k.mono fun l k => (h l).eventually_le_const (k.trans_lt s.2))).mono
    fun _ h _ t => le_of_forall_lt_rat_imp_le fun s l => le_of_tendsto t (h ⟨s, l⟩)

def rep (x : Up F) : I → F := (mk₃_surjective x).choose

@[simp] theorem mk_rep (x : Up F) : mk₃ (rep x) = x := (mk₃_surjective x).choose_spec

def along (ℓ : I → ℕ) (x : ℕ → Up F) : Up F := mk₃ fun q => rep (x (ℓ q)) q

theorem along_eq {x : ℕ → Up F} {a : ℕ → I → F} (h : ∀ᶠ l in atTop, mk₃ (a l) = x l) : ∀ᶠ ℓ in slow, along ℓ x = mk₃ fun q => a (ℓ q) q :=
  (slow_le (r := 0) (fun l => tendsto_mk₃ (rep (x l) - a l)) (h.mono fun _ e => by rw [RingHom.map_sub, mk_rep, e, sub_self, norm_zero])).mono fun ℓ h => by
    rw [← sub_eq_zero, along, ← RingHom.map_sub, ← norm_le_zero_iff]; exact h _ (tendsto_mk₃ _)

def matrixSeqDiagonal (ℓ : I → ℕ) (x : ℕ → Matrix α β (Up F)) : Matrix α β (Up F) := .of fun a b => along ℓ (x · a b)

omit [Fintype α] [Fintype β] in
@[simp] theorem matrixSeqDiagonal_const (ℓ) (x : Matrix α β (Up F)) : matrixSeqDiagonal ℓ (fun _ => x) = x := Matrix.ext fun _ _ => mk_rep _

def matrixRepresentative (x : Matrix α β (Up F)) (q : I) : Matrix α β F := x.map (rep · q)

omit [Fintype α] [Fintype β] in
@[simp] theorem limitMatrix_rep (x : Matrix α β (Up F)) : limitMatrix (matrixRepresentative x) = x := Matrix.ext fun _ _ => mk_rep _

theorem matrixSeqDiagonal_eq {x : ℕ → Matrix α β (Up F)} {a : ℕ → I → Matrix α β F} (h : ∀ᶠ l in atTop, limitMatrix (a l) = x l) :
    ∀ᶠ ℓ in slow, matrixSeqDiagonal ℓ x = limitMatrix fun q => a (ℓ q) q :=
  (eventually_all.2 fun i => eventually_all.2 fun j => along_eq (x := (x · i j)) (a := (a · · i j)) (h.mono fun _ e => congrFun₂ e i j)).mono fun _ => Matrix.ext

theorem matrixSeqDiagonal_mul {x : ℕ → Matrix α β (Up F)} {y : ℕ → Matrix β γ (Up F)} {z : ℕ → _} (h : ∀ᶠ l in atTop, x l * y l = z l) :
    ∀ᶠ ℓ in slow, matrixSeqDiagonal ℓ x * matrixSeqDiagonal ℓ y = matrixSeqDiagonal ℓ z :=
  (matrixSeqDiagonal_eq (x := z) (a := fun l q => matrixRepresentative (x l) q * matrixRepresentative (y l) q) (h.mono fun _ e => by rwa [limitMatrix_mul₂, limitMatrix_rep, limitMatrix_rep])).mono fun _ e =>
    (e.trans (limitMatrix_mul₂ ..)).symm

theorem matrixSeqDiagonal_emb (x : ℕ → Matrix α β (Up K)) : ∀ᶠ ℓ in slow, matrixSeqDiagonal ℓ (fun l => (x l).map (emb _ (Up F))) = (matrixSeqDiagonal ℓ x).map (emb _ (Up F)) :=
  (matrixSeqDiagonal_eq (a := fun l q => (matrixRepresentative (x l) q).map (emb K F)) (.of_forall fun _ => Matrix.ext fun _ _ => (emb_mk₃ _).symm.trans (congrArg _ (mk_rep _)))).mono
    fun _ e => e.trans (Matrix.ext fun _ _ => (emb_mk₃ _).symm)

theorem rk_matrixSeqDiagonal {x : ℕ → Matrix α β (Up F)} (h : ∀ᶠ l in atTop, Mx.rk (x l) ≤ r) : ∀ᶠ ℓ in slow, Mx.rk (matrixSeqDiagonal ℓ x) ≤ r :=
  (slow_le (fun l => tendsto_limitMatrix (matrixRepresentative (x l))) (by simpa only [limitMatrix_rep] using h)).mono fun ℓ h => h _ (tendsto_limitMatrix fun q => matrixRepresentative (x (ℓ q)) q)

namespace Pads
variable (S : Pads K F)

def Frac (v : ℝ × ℝ) (r : ℝ) (y : Matrix γ β (Up F)) (z : Matrix γ α (Up F)) : Prop :=
  ∃ (q : Matrix β β (Up F)) (p : Matrix α β (Up F)), (∀ a b, S.IsSample v (q a b)) ∧ (∀ a b, S.IsSample v (p a b)) ∧ y * q = z * p ∧ card β - r ≤ Mx.rk q

variable {S} {y : Matrix γ β (Up F)} {z : Matrix γ α (Up F)}

theorem IsSample.along {x : ℕ → Up F} (h : ∀ᶠ l in atTop, S.IsSample v (x l)) : ∀ᶠ ℓ in slow, S.IsSample v (along ℓ x) :=
  let ⟨c, e⟩ := h.choice; (along_eq e).mono fun ℓ e => ⟨fun q => c (ℓ q) q, e.symm⟩

namespace Frac

omit [Fintype γ] in
theorem mono (l : r ≤ s) : S.Frac v r y z → S.Frac v s y z | ⟨q, p, a, b, e, k⟩ => ⟨q, p, a, b, e, by linarith⟩

omit [Fintype ι] in
theorem mul (A : Matrix ι γ (Up F)) : S.Frac v r y z → S.Frac v r (A * y) (A * z) | ⟨q, p, a, b, e, k⟩ => ⟨q, p, a, b, by simp only [Matrix.mul_assoc, e], k⟩

theorem rk_le : S.Frac v r y z → Mx.rk y ≤ Mx.rk z + r | ⟨q, p, _, _, e, k⟩ => by linarith [e ▸ Mx.rk_sylvester y q, Mx.rk_mul_le_left z p]

theorem along {y : ℕ → Matrix γ β (Up F)} {z : ℕ → Matrix γ α (Up F)} (h : ∀ᶠ l in atTop, S.Frac v r (y l) (z l)) : ∀ᶠ ℓ in slow, S.Frac v r (matrixSeqDiagonal ℓ y) (matrixSeqDiagonal ℓ z) := by
  obtain ⟨q, h⟩ := h.choice
  obtain ⟨p, h⟩ := h.choice
  filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b => IsSample.along (h.mono fun _ h => h.1 a b),
    eventually_all.2 fun a => eventually_all.2 fun b => IsSample.along (h.mono fun _ h => h.2.1 a b), matrixSeqDiagonal_mul (h.mono fun _ h => h.2.2.1),
    matrixSeqDiagonal_mul (x := z) (y := p) (.of_forall fun _ => rfl),
    slow_le (r := r) (fun l => (tendsto_limitMatrix (matrixRepresentative (q l))).const_sub (card β : ℝ)) (h.mono fun _ h => by rw [limitMatrix_rep]; linarith [h.2.2.2])] with ℓ a b c d e
  exact ⟨matrixSeqDiagonal ℓ q, matrixSeqDiagonal ℓ p, a, b, c.trans d.symm, sub_le_comm.1 (e _ ((tendsto_limitMatrix fun i => matrixRepresentative (q (ℓ i)) i).const_sub _))⟩

end FormsAsCovers.Summit.Prime.Yoneda.Pads.Frac
