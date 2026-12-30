import Gln.GaussianModel.SteinbergRankThree.Picard.Lifting
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.GradedModules

noncomputable section

namespace SteinbergRankThree.Picard
open GaussianFoundations Lin.Sub Filter Topology Finset

variable {κ S R ι μ α β : Type} [Finite ι] [Finite μ] [Finite α] [Finite β] [CommRing S] [Ring R] {sec : (κ → ℕ) → AddSubgroup S} {D : κ → ℕ}
  {Ω : Lin} [Ranked Ω]

def homology (K : Ω.Map ι ι) (A B : Ω.Sub ι) : ℝ := exc (A ⊓ K.preimage B) (K.image A ⊔ B)

theorem homology_preimage {K : Ω.Map ι ι} {K' : Ω.Map μ μ} {f : Ω.Map ι μ} {T N} (Z) (inj : ∀ x ∈ T, f x = 0 → x = 0) (comm : ∀ x ∈ T, K x ∈ T ∧ f (K x) = K' (f x))
    (le : N ≤ f.image T) (mem : K'.image N ≤ N) : homology K (T ⊓ f.preimage N) (T ⊓ f.preimage (N ⊓ Z)) = homology K' N Z := by
  have rank {X} (l : X ≤ T) : rk (f.image X) = rk X := by
    rw [← f.rk_exact X, show X ⊓ f.ker = ⊥ from eq_bot_iff.2 fun x m => Lin.Sub.mem_bot.2 (inj x (l m.1) (by simpa [Lin.Map.ker] using m.2))]; simp
  have l : K.image (T ⊓ f.preimage N) ⊔ T ⊓ f.preimage (N ⊓ Z) ≤ T :=
    sup_le (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (comm x m.1).1) inf_le_left
  rw [homology, exc, ← rank l, ← rank (sup_le (inf_le_of_left_le inf_le_left) l), Lin.Map.image_sup, ← exc]
  refine (congrArg₂ exc (x' := N ⊓ K'.preimage Z) (y' := N ⊓ (K'.image N ⊔ Z)) ?_ ?_).trans ?_
  · rw [← inf_eq_right.2 (inf_le_of_left_le (b := K'.preimage Z) le), ← Lin.Map.image_inf_preimage]
    congr 1; ext x
    have := comm x; have : f x ∈ N → K' (f x) ∈ N := fun m => mem (Lin.Map.mem_image.2 ⟨_, m, rfl⟩)
    simp only [Lin.Sub.mem_inf, Lin.Map.mem_preimage]; grind
  · rw [inf_comm N (_ ⊔ _), sup_inf_assoc_of_le _ mem, Lin.Map.image_sup, Lin.Map.image_inf_preimage f]
    refine congrArg₂ _ ?_ (by order)
    conv_rhs => rw [← inf_eq_right.2 le, ← Lin.Map.image_inf_preimage]
    ext; simp only [← Lin.Map.image_comp, Lin.Map.mem_image, Lin.Map.comp_apply]
    exact exists_congr fun x => and_congr_right fun m => by rw [(comm x m.1).2]
  · simp only [homology, excess_eq_rank_sub_rank_inf₂]; congr 2; order

namespace Lifting
variable {k : Lin} [Ranked k] {graph : R → k.Sub (Unit ⊕ Unit)} {ϖ idle 𝒴} (ℒ : Lifting graph ϖ idle 𝒴) (e : Emb k Ω)

def Near (Y : ∀ i, (ℒ.T i).L.Sub ι) (X : Ω.Sub ι) : Prop := ∃ Z, e Z = X ∧ ℒ.Λ.lim Y = ℒ.emb Z

def Tends (g : ∀ i, (ℒ.T i).L.Map ι μ) (f : Ω.Map ι μ) : Prop := ℒ.Near e (fun i => (g i).graph) f.graph

variable {ℒ e}

namespace Near
variable {X Y : Ω.Sub ι} {X' Y' : ∀ i, (ℒ.T i).L.Sub ι}

theorem top : ℒ.Near e (fun _ => ⊤) (⊤ : Ω.Sub ι) := ⟨⊤, by simp⟩
theorem bot : ℒ.Near e (fun _ => ⊥) (⊥ : Ω.Sub ι) := ⟨⊥, by simp⟩
theorem inf : ℒ.Near e X' X → ℒ.Near e Y' Y → ℒ.Near e (fun i => X' i ⊓ Y' i) (X ⊓ Y) := fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨X ⊓ Y, by simp [h, k]⟩
theorem sup : ℒ.Near e X' X → ℒ.Near e Y' Y → ℒ.Near e (fun i => X' i ⊔ Y' i) (X ⊔ Y) := fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨X ⊔ Y, by simp [h, k]⟩

theorem pi {X : α → Ω.Sub ι} {X' : α → _} (h : ∀ a, ℒ.Near e (X' a) (X a)) : ℒ.Near e (fun i => .pi (X' · i)) (.pi X) := by
  choose Z h using h; exact ⟨.pi Z, by simp [h]⟩

theorem tendsto_rk : ℒ.Near e X' X → Tendsto (fun i => rk (X' i)) ℒ.𝒰 (𝓝 (rk X)) := fun ⟨_, h, k⟩ => by simpa [← h, k] using ℒ.Λ.tendsto_rk X'

end Near

namespace Tends

theorem ofMat (f : Mat ι μ) : ℒ.Tends e (fun _ => .ofMat f) (.ofMat f) := ⟨relOfMat f, by simp [Lin.Map.graph_ofMat, relOfMat]⟩

theorem comp {f : Ω.Map μ α} {f' : Ω.Map ι μ} {g g'} : ℒ.Tends e g f → ℒ.Tends e g' f' → ℒ.Tends e (fun i => (g i).comp (g' i)) (f.comp f') :=
  fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨X.relComp Y, by simp [h, k, Lin.Map.graph_comp, relComp, relSymm]⟩

theorem tuple {f : α → Ω.Map ι μ} {g : α → _} (h : ∀ a, ℒ.Tends e (g a) (f a)) : ℒ.Tends e (fun i => .tuple (g · i)) (.tuple f) := by
  choose Z h using h
  exact ⟨inter fun a => (Z a).comap (.prod 1 (.pull (a, ·))), by simp [h, Lin.Map.graph_tuple]⟩

theorem matrix {f : β → α → Ω.Map ι μ} {g : β → α → _} (h : ∀ b a, ℒ.Tends e (g b a) (f b a)) : ℒ.Tends e (fun i => .matrix (g · · i)) (.matrix f) :=
  tuple fun b => (ofMat _).comp (tuple fun a => (h b a).comp (ofMat _))

theorem image {f : Ω.Map ι μ} {g X Y} : ℒ.Tends e g f → ℒ.Near e Y X → ℒ.Near e (fun i => (g i).image (Y i)) (f.image X) :=
  fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨X.relImage Y, by simp [h, k, Lin.Map.image, relImage]⟩

theorem preimage {f : Ω.Map ι μ} {g X Y} : ℒ.Tends e g f → ℒ.Near e Y X → ℒ.Near e (fun i => (g i).preimage (Y i)) (f.preimage X) :=
  fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨X.relPreimage Y, by simp [h, k, Lin.Map.preimage, relPreimage]⟩

theorem homology {f : Ω.Map ι ι} {g A B A' B'} (h : ℒ.Tends e g f) (a : ℒ.Near e A' A) (b : ℒ.Near e B' B) :
    Tendsto (fun i => homology (g i) (A' i) (B' i)) ℒ.𝒰 (𝓝 (homology f A B)) :=
  have k := (h.image a).sup b; ((a.inf (h.preimage b)).sup k).tendsto_rk.sub k.tendsto_rk

end Tends
end Lifting

variable (sec D R) in
structure Presented where
  op (a b : κ → ℕ) : S → R
  one_mem : 1 ∈ sec 0
  op_add {a d b s t} : a + d = b → b ≤ D → s ∈ sec d → t ∈ sec d → op a b (s + t) = op a b s + op a b t
  op_mul {a d b e c s t} : a + d = b → b + e = c → c ≤ D → s ∈ sec e → t ∈ sec d → op a c (s * t) = op b c s * op a b t

namespace Presented
variable (P : Presented R sec D) (φ : R →+* Ω.Map Unit Unit) (a d : κ → ℕ) {n : ℕ} (s : Fin n → S)

abbrev graded : Graded sec D where
  L := Ω
  top a := (φ (P.op a a 1)).image ⊤
  bot := ⊥
  bot_le _ := bot_le
  act a b s := φ (P.op a b s)
  act_top {a d b s x} e l m _ := Lin.Map.mem_image.2 ⟨φ (P.op a b s) x, trivial, by
    simpa using congr(φ $(P.op_mul e (add_zero b) l P.one_mem m) x).symm⟩
  act_bot := by simp +contextual
  act_one {a _} l m := by
    obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m
    simpa using congr(φ $(P.op_mul (add_zero a) (add_zero a) l P.one_mem P.one_mem) x).symm
  act_add e l s t _ := by simp [P.op_add e l s t]
  act_mul e f l s t _ := by simp [P.op_mul e f l s t]

def koszul : Matrix (Finset (Fin n)) (Finset (Fin n)) R :=
  .of fun I J => ∑ c ∈ I, if I.erase c = J then (-1 : ℤ) ^ #(I.filter (· < c)) • P.op (a + #J • d) (a + #I • d) (s c) else 0

theorem koszul_eq : (P.graded φ).koszul a d s = .matrix fun I J => φ (P.koszul a d s I J) := by
  simp only [Graded.koszul, koszul, Matrix.of_apply, map_sum, apply_ite φ, map_zsmul, map_zero]

variable (n) in
def terms : Matrix (Finset (Fin n)) (Finset (Fin n)) R := .diagonal fun I => P.op (a + #I • d) (a + #I • d) 1

def Splits : Prop := ∀ a, a + n • d ≤ D → ∃ h k : Matrix _ _ R, P.koszul a d s * (P.terms a d n * h) + k * P.koszul a d s = P.terms a d n

variable {P d s} in
theorem Splits.exact (h : P.Splits d s) : (P.graded φ).Exact d s := fun a l => by
  obtain ⟨h, k, e⟩ := h a l
  let M (h : Matrix (Finset (Fin n)) (Finset (Fin n)) R) := Lin.Map.matrix fun I J => φ (h I J)
  have sum (f : Finset (Fin n) → Ω.Map Unit Unit) (x) : (∑ I, f I) x = ∑ I, f I x :=
    map_sum (AddMonoidHom.mk' (fun f : Ω.Map Unit Unit => f x) fun _ _ => rfl) ..
  have mul (h k x) : M (h * k) x = M h (M k x) := by
    ext; simp only [M, Lin.Map.matrix_apply, Matrix.mul_apply, map_sum, sum, ← Finset.sum_apply]; rw [sum_comm]; simp
  refine (excess_eq_zero₂.2 (le_sup_of_le_left fun x ⟨m, z⟩ => ?_)).le
  have terms (x) : M (P.terms a d n) x = fun p => φ (P.op (a + #p.1 • d) (a + #p.1 • d) 1) (fun i => x (p.1, i)) p.2 := by
    ext p; simp only [M, Lin.Map.matrix_apply]; rw [sum_eq_single p.1] <;> simp +contextual [terms, Matrix.diagonal_apply_ne']
  rw [koszul_eq] at z ⊢
  replace z : M (P.koszul a d s) x = 0 := funext fun p => by
    simpa [M] using congrFun (Lin.Sub.mem_bot.1 (Lin.Sub.mem_pi.1 (Lin.Map.mem_preimage.1 z) p.1)) p.2
  have add (h k) : M (h + k) x = M h x + M k x := by ext; simp [M, sum_add_distrib]
  replace e := congr(M $e x)
  rw [add, mul, mul, mul, z, map_zero, add_zero] at e
  refine Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_pi.2 fun I => ?_, e.trans ?_⟩ <;> rw [terms]
  · exact Lin.Map.mem_image.2 ⟨fun i => M h x (I, i), trivial, rfl⟩
  · exact funext fun p => congrFun ((P.graded φ).act_one (le_trans (by gcongr; simpa using card_le_univ p.1) l) (Lin.Sub.mem_pi.1 m p.1)) p.2

end Presented

variable {k : Lin} [Ranked k] (e : Emb k Ω) (φ : R →+* Ω.Map Unit Unit) (idle : Set R) (𝒴 : Class k)

variable (sec D) in
inductive Coherent : ((κ → ℕ) → (κ → ℕ) → S → R) → ((κ → ℕ) → Ω.Sub Unit) → Prop
  | rational {op} (p : (κ → ℕ) → R) : (∀ {a d b s}, a + d = b → b ≤ D → s ∈ sec d → p b ∣ op a b s * p a) → Coherent op fun a => (φ (p a)).image ⊤
  | const {op} {Y : k.Sub Unit} : 𝒴 Y → (∀ a b s, op a b s ∈ idle) → Coherent op fun _ => e Y
  | inf {op X Y} : Coherent op X → Coherent op Y → Coherent op (X ⊓ Y)
  | sup {op X Y} : Coherent op X → Coherent op Y → Coherent op (X ⊔ Y)
  | preimage {op op' X} (f : (κ → ℕ) → R) : Coherent op' X → (∀ {a d b s}, a + d = b → b ≤ D → s ∈ sec d → f b * op a b s = op' a b s * f a) →
    Coherent op fun a => (φ (f a)).preimage (X a)

variable {e φ idle 𝒴} {ϖ : R} {graph : R → k.Sub (Unit ⊕ Unit)} (eq : ∀ r, e (graph r) = (φ r).graph)
include eq

theorem Coherent.exists_lift (ℒ : Lifting graph ϖ idle 𝒴) {op X} (h : Coherent sec D e φ idle 𝒴 op X) : ∃ Y : (κ → ℕ) → _, (∀ a, ℒ.Near e (Y a) (X a)) ∧
    ∀ i {a d b s}, a + d = b → b ≤ D → s ∈ sec d → ∀ x ∈ Y a i, (ℒ.T i).act (op a b s) x ∈ Y b i := by
  have tends (r) : ℒ.Tends e (fun i => (ℒ.T i).act r) (φ r) := ⟨_, eq r, ℒ.lim_graph r⟩
  induction h with
  | rational p h =>
    refine ⟨_, fun a => (tends (p a)).image .top, fun i _ _ _ _ e l m x k => ?_⟩
    obtain ⟨r, e⟩ := h e l m
    obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 k
    exact Lin.Map.mem_image.2 ⟨(ℒ.T i).act r y, trivial, by simpa using congr((ℒ.T i).act $e y).symm⟩
  | const y m => exact have ⟨Y, e, h⟩ := ℒ.stable y; ⟨fun _ => Y, fun _ => ⟨_, rfl, e⟩, fun i _ _ _ _ _ _ _ => h i _ (m ..)⟩
  | inf _ _ h k =>
    obtain ⟨X, x, h⟩ := h; obtain ⟨Y, y, k⟩ := k
    exact ⟨_, fun a => (x a).inf (y a), fun i _ _ _ _ e l m z p => ⟨h i e l m z p.1, k i e l m z p.2⟩⟩
  | sup _ _ h k =>
    obtain ⟨X, x, h⟩ := h; obtain ⟨Y, y, k⟩ := k
    exact ⟨_, fun a => (x a).sup (y a), fun i _ _ _ _ e l m z p => have ⟨a, p, b, q, s⟩ := Lin.Sub.mem_sup.1 p
      Lin.Sub.mem_sup.2 ⟨_, h i e l m a p, _, k i e l m b q, by rw [← s, map_add]⟩⟩
  | preimage f _ c h =>
    obtain ⟨X, x, h⟩ := h
    refine ⟨_, fun a => (tends (f a)).preimage (x a), fun i _ _ _ _ e l m z p => Lin.Map.mem_preimage.2 ?_⟩
    convert h i e l m _ (Lin.Map.mem_preimage.1 p) using 1
    simpa using congr((ℒ.T i).act $(c e l m) z)

theorem Presented.exists_torsion [Fintype κ] [DecidableEq κ] (P : Presented R sec D) (h : Imitable graph ϖ idle 𝒴) {X Y}
    (cx : Coherent sec D e φ idle 𝒴 P.op X) (cy : Coherent sec D e φ idle 𝒴 P.op Y) {n : κ → ℕ} (x : ∀ j, Fin (n j) → S) {η : ℝ} (p : 0 < η) :
    letI A := (P.graded φ).top ⊓ X; letI B := A ⊓ Y
    ∃ (T : Torsion ϖ) (A' B' : (P.graded T.act).Sub) (l : B'.obj ≤ A'.obj), ∀ a ≤ D, |rk (A'.obj a) - rk (B'.obj a) - (rk (A a) - rk (B a))| ≤ η ∧
      ∀ j, letI d := Pi.single j 1; letI c := Graded.chains (L := Ω) a d (n j); letI K := (P.graded φ).koszul a d (x j)
        A'.graded.defect a d (x j) ≤ homology K (c A) (c ⊥) + η ∧ (A'.quot B' l).defect a d (x j) ≤ homology K (c A) (c B) + η := by
  obtain ⟨ℒ⟩ := h.nonempty_lifting
  have tends (r) : ℒ.Tends e (fun i => (ℒ.T i).act r) (φ r) := ⟨_, eq r, ℒ.lim_graph r⟩
  obtain ⟨X', ex, sx⟩ := cx.exists_lift eq ℒ
  obtain ⟨Y', ey, sy⟩ := cy.exists_lift eq ℒ
  let A' (i) : (P.graded (ℒ.T i).act).Sub := ⟨fun a => (P.graded (ℒ.T i).act).top a ⊓ X' a i, fun _ => bot_le, fun _ => inf_le_left,
    fun e l m k => ⟨Graded.act_top _ e l m k.1, sx i e l m _ k.2⟩⟩
  let B' (i) : (P.graded (ℒ.T i).act).Sub := ⟨fun a => (A' i).obj a ⊓ Y' a i, fun _ => bot_le, fun _ => inf_le_of_left_le inf_le_left,
    fun e l m k => ⟨(A' i).act_mem e l m k.1, sy i e l m _ k.2⟩⟩
  have ea (a) := ((tends (P.op a a 1)).image .top).inf (ex a)
  have eb (a) := (ea a).inf (ey a)
  have t (a j) : ℒ.Tends e (fun i => (P.graded (ℒ.T i).act).koszul a (Pi.single j 1) (x j)) ((P.graded φ).koszul a (Pi.single j 1) (x j)) := by
    simp only [koszul_eq]; exact .matrix fun _ _ => tends _
  have defect (a j) {Z : _ → _} {W : _ → Ω.Sub Unit} (z : ∀ a, ℒ.Near e (Z a) (W a)) :=
    ((t a j).homology (.pi fun I => ea (a + #I • Pi.single j 1)) (.pi fun I => z (a + #I • Pi.single j 1))).eventually_le_const (lt_add_of_pos_right _ p)
  obtain ⟨i, k⟩ := ((Set.finite_Iic D).eventually_all.2 fun a _ =>
    (((ea a).tendsto_rk.sub (eb a).tendsto_rk).eventually_mem (Metric.closedBall_mem_nhds _ p)).and <| eventually_all.2 fun j =>
      (defect a j fun _ => .bot).and (defect a j eb)).exists
  exact ⟨ℒ.T i, A' i, B' i, fun _ => inf_le_left, k⟩

end SteinbergRankThree.Picard
