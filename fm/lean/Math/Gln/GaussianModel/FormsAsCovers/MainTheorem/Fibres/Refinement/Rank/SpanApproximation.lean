import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.SubspaceTrimming
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.SubmoduleOfSubspace

noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over RamanujanBound Matrix Yoneda NearSectionPair MulOpposite
open Grand.Limit (Divisors IsConvex)
open Products (xs relLength_mono₂ relLength_triangle₂)

local notation "I" => ℕ × ℕ × ℕ

variable {F Ω P J ι κ α β : Type} [OpField F] [OpField Ω] [OpField J] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H}
  [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {a b o : Deg H} {U V : Set Site} {ε δ : ℝ} {φ : F →ₒ Ω} (W : Plane S φ T.reserved)

theorem many {g : Deg H} (c : IsConvex g.1) (t : ℕ) : IsConvex (t • g).1 := Nat.cast_smul_eq_nsmul ℝ t g ▸ Divisors.smul_mem t.cast_nonneg c

theorem xs_sup_le_card_mul {γ : Type} {s : Finset γ} {A : γ → Submodule Jᵐᵒᵖ (α → J)} {B} (h : ∀ i ∈ s, xs (A i) B ≤ ε) : xs (s.sup A) B ≤ s.card * ε := by
  induction s using Finset.cons_induction with
  | empty => simp [xs]
  | cons i s _ ih => simpa [add_mul, add_comm] using relLength_sup_sup_le.trans (add_le_add (h i (by simp)) (ih fun i m => h i (by simp [m])))

section
variable {V : Type} [AddCommGroup V] [Module Jᵐᵒᵖ V]

theorem comap_unit_iSup {γ : Sort*} (A : γ → Submodule Jᵐᵒᵖ V) : (⨆ i, A i).comap (.proj (φ := fun _ => V) ()) = ⨆ i, (A i).comap (.proj (φ := fun _ => V) ()) := by
  have e (A : Submodule Jᵐᵒᵖ V) : A.comap (.proj (φ := fun _ => V) ()) = _ := Submodule.comap_equiv_eq_map_symm (.funUnique Unit Jᵐᵒᵖ V) A
  simp only [e, Submodule.map_iSup]

theorem comap_unit_sup (A B : Submodule Jᵐᵒᵖ V) : (A ⊔ B).comap (.proj (φ := fun _ => V) ()) = A.comap (.proj (φ := fun _ => V) ()) ⊔ B.comap (.proj (φ := fun _ => V) ()) := by
  simpa only [iSup_bool_eq] using! comap_unit_iSup (cond · A B)

theorem comap_unit_bot : (⊥ : Submodule Jᵐᵒᵖ V).comap (.proj (φ := fun _ => V) ()) = ⊥ := le_bot_iff.1 fun _ m => funext fun _ => m

end

theorem injective_hom (j : J →+* F) : Function.Injective j := (injective_iff_map_eq_zero j).2 fun x z => norm_eq_zero.1 (by rw [← norm_hom j, z, norm_zero])

theorem img_columns (x : Matrix α β J) : Mx.img x = ⨆ c, Mx.img (replicateCol Unit (x · c)) := by
  classical
  refine le_antisymm ?_ (iSup_le fun c => ?_) <;> rintro _ ⟨v, rfl⟩
  · exact Set.mem_of_eq_of_mem (by ext; simp [mulVec, dotProduct]) (Submodule.sum_mem_iSup fun c => Mx.mem_img.2 ⟨fun _ => v c, rfl⟩)
  exact ⟨Pi.single c (v ()), by ext; simp [mulVec, dotProduct, Pi.single_apply]⟩

theorem close_columns (x z : α → J) : Close (∑ r, ‖x r - z r‖) (Mx.img (replicateCol Unit x)) (Mx.img (replicateCol Unit z)) := by
  have le (x z : α → J) : xs (Mx.img (replicateCol Unit x)) (Mx.img (replicateCol Unit z)) ≤ ∑ r, ‖x r - z r‖ := by
    grw [relLength_mono₂ (A' := Mx.img (replicateCol Unit (x - z)) ⊔ Mx.img (replicateCol Unit z)) ?_ le_rfl, Products.relLength_sup_self, relLength_mono₂ le_rfl bot_le]
    · exact (mass_img _).trans_le ((Mx.rk_le_sum _).trans_eq (by simp))
    rintro _ ⟨v, rfl⟩; exact Submodule.mem_sup.2 ⟨_, ⟨v, rfl⟩, _, ⟨v, rfl⟩, by ext; simp [mulVec, dotProduct, sub_mul]⟩
  exact ⟨le x z, (le z x).trans (by simp only [norm_sub_rev, le_rfl])⟩

theorem exists_equations (j : J →+* F) (w : Matrix α β J) : ∃ e : Matrix α α J, ∀ v, v ∈ Mx.img (w.map j) ↔ e.map j *ᵥ v = 0 := by
  classical
  obtain ⟨i, e⟩ := Inner.exists_inverse w
  refine ⟨1 - w * i, fun v => ⟨?_, fun z => ⟨i.map j *ᵥ v, ?_⟩⟩⟩
  · rintro ⟨v, rfl⟩; exact (mulVec_mulVec ..).trans (by simp [← Matrix.map_mul, Matrix.sub_mul, e])
  simpa [Matrix.map_sub, sub_mulVec, sub_eq_zero, eq_comm] using z

namespace Yoneda.Plane
variable {𝒪 : Order Y.C F} {c : ι → Deg H} {c' : κ → Deg H} {k : ι → ℕ} {l : κ → ℕ} (A : ∀ i, T.Frame L 𝒪 (c i) (k i))

def Nears (𝒩 : T.Family L c) (X : Submodule (Up W.E)ᵐᵒᵖ ((Σ i, Fin (k i)) → Up W.E)) (ε : ℝ) : Prop :=
  ∃ 𝒵 Z, W.Matches A 𝒵 Z ∧ Close ε X Z ∧ ∀ᶠ n : ℕ in atTop, Close (ε * n ^ 2) (𝒩 (n, n)) (𝒵 (n, n))

variable {W A} {𝒩 𝒦 : T.Family L c} {Z Z' : Submodule (Up W.E)ᵐᵒᵖ ((Σ i, Fin (k i)) → Up W.E)}

theorem Nears.sup : W.Nears A 𝒩 Z ε → W.Nears A 𝒦 Z' δ → W.Nears A (𝒩 ⊔ 𝒦) (Z ⊔ Z') (ε + δ) :=
  fun ⟨_, _, m, x, y⟩ ⟨_, _, n, u, v⟩ => ⟨_, _, m.sup n, x.sup u, (y.and v).mono fun _ k => (k.1.sup k.2).mono (add_mul ..).ge⟩

theorem Nears.mono (l : ε ≤ δ) : W.Nears A 𝒩 Z ε → W.Nears A 𝒩 Z δ := fun ⟨_, _, m, x, y⟩ => ⟨_, _, m, x.mono l, y.mono fun _ k => k.mono (by gcongr)⟩

theorem Nears.sum {γ : Type} {s : Finset γ} {𝒩 : γ → T.Family L c} {Z} (h : ∀ i ∈ s, W.Nears A (𝒩 i) (Z i) ε) : W.Nears A (s.sup 𝒩) (s.sup Z) (s.card * ε) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨_, _, .bot, by simp [Close, xs], by simp [Close, xs]⟩
  | cons i s _ ih => simpa [add_mul, add_comm] using (h i (by simp)).sup (ih fun i m => h i (by simp [m]))

theorem Nears.map (B : ∀ j, T.Frame L 𝒪 (c' j) (l j)) (f : ∀ j i, T.Maps M (c i) (c' j)) :
    W.Nears A 𝒩 Z ε → W.Nears B (fun v => (𝒩 v).map (push L f _)) (Z.map (Mx.lin (W.lift (pushMat A B f)))) ε :=
  fun ⟨_, _, m, x, y⟩ => ⟨_, _, m.map B f, x.map _, y.mono fun _ k => k.map _⟩

theorem Nears.close (k : Close δ Z' Z) : W.Nears A 𝒩 Z ε → W.Nears A 𝒩 Z' (δ + ε) := fun ⟨_, _, m, x, y⟩ =>
  ⟨_, _, m, ⟨by grw [relLength_triangle₂ _ Z, k.1, x.1], by grw [relLength_triangle₂ _ Z, k.2, x.2, add_comm]⟩, y.mono fun _ l => l.mono (by gcongr; exact le_add_of_nonneg_left (ENNReal.toReal_nonneg.trans k.1))⟩

theorem Nears.abs_le (clears : T.Clears) {r} (t : Grows (fun v => mass (𝒩 (v - 1))) r) : W.Nears A 𝒩 Z ε → |r - mass Z| ≤ 2 * ε := by
  rintro ⟨𝒵, X, m, x, y⟩
  have own := tendsto_diag (m.tendsto clears) 1
  have : |r - mass X| ≤ ε := le_of_tendsto (t.diag.sub own).abs <| by
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [y] with n k
    have := ENNReal.toReal_nonneg.trans x.1
    grw [show (((n + 1 : ℕ) : ℝ), ((n + 1 : ℕ) : ℝ)) - 1 = ((n : ℝ), (n : ℝ)) by ext <;> simp, ← sub_div, abs_div, k.abs_le, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    gcongr; simp
  grw [abs_sub_le r (mass X), this, abs_sub_comm, x.abs_le, two_mul]

end Yoneda.Plane

namespace Yoneda.Sites
variable {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ} (R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)) (j : J →+* Up W.E) (p : IsConvex a.1) (q : IsConvex b.1)

local notation "𝐞" => emb (Up (Over.C Y)) (Up F)

abbrev Space (k : Deg H → ℕ) (a : Deg H) := Submodule (Up W.E)ᵐᵒᵖ ((Σ _ : Unit, Fin (k a)) → Up W.E)

abbrev step (s : I → Y.Ring) := W.lift (Room.column (R a p).1 (fun _ : Unit => (R b q).1) fun _ => QuaternionForms.move T.free s)

def IsBounded (Z : Space W k a) : Prop := (∀ v ∈ Z, W.lift (R a p).one *ᵥ (v ⟨(), ·⟩) = (v ⟨(), ·⟩)) ∧ ∃ (β : Type) (_ : Fintype β) (x : Matrix _ β J), Mx.img (x.map j) = Z

def IsReal (Z : Space W k a) : Prop := IsBounded W R j p Z ∧ ∃ (U : Set Site) (𝒵 : _), U.Countable ∧ W.IsStable U 𝒵 ∧ W.Matches (fun _ : Unit => (R a p).1.1) 𝒵 Z

structure Sub where
  row {a : Deg H} : IsConvex a.1 → Space W k a
  bounded {a : Deg H} (p : IsConvex a.1) : IsBounded W R j p (row p)
  keeps {a b : Deg H} (p : IsConvex a.1) (q : IsConvex b.1) : IsConvex (b - a).1 →
    ∃ V : Set Site, V.Countable ∧ ∀ ⦃s : I → Y.Ring⦄, Joins a b s → Lies Vᶜ s → (row p).map (Mx.lin (step W R p q s)) ≤ row q

structure Holds : Prop where
  bounds : W.Bounds j
  clears : T.Clears
  embeds : ∃ Φ : Up W.E →+* UltraPower B.E tripleUltrafilter, ∀ z, Φ (up W.j z) = N.Φ z
  mem {a b s} (m : Joins a b s) (r c) : step W R m.1 m.2 s r c ∈ j.range

theorem rows_inv : (R a p).V.map 𝐞 * (R a p).U.map 𝐞 = (R a p).one := (Matrix.map_mul (f := RingHomClass.toRingHom 𝐞)).symm.trans (congrArg (Matrix.map · _) (R a p).inv)

theorem isFree_move {s : I → Y.Ring} (m : Joins a b s) (c : IsConvex (b - a).1) : T.IsFree (a + o) (b + o) (QuaternionForms.move T.free s) :=
  (T.fresh_move Set.countable_empty (by simpa using m.3) (by simpa using c) (by simpa using Nominal.lies s)).free

variable {W R j p q} {Z : Space W k a} {Z' : Space W k b} (h : Holds W R j)
include h

theorem IsBounded.exists_real (b : IsBounded W R j p Z) (pos : 0 < ε) : ∃ X, IsReal W R j p X ∧ Close ε Z X := by
  classical
  obtain ⟨fix, β, _, x, rfl⟩ := b
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt pos (Fintype.card β * k a)
  choose v b z plain eq unit near using fun c => h.bounds.exists_vector (fun _ : Unit => (R a p).1.1) (fun _ => (R a p).generates) (x := (x · c))
    (fun _ => fix (j <| x · c) ⟨Pi.single c 1, by ext; simp⟩) δ0
  have own (c) (w) (m : w ∈ Mx.img ((v c).val fun _ => (R a p).1.1)) : W.lift (R a p).one *ᵥ (w ⟨(), ·⟩) = (w ⟨(), ·⟩) := by
    obtain ⟨w, rfl⟩ := m
    change _ *ᵥ (W.lift (mx (R a p).G ((v c).e ())) * (v c).y.submatrix (⟨(), ·⟩) id) *ᵥ w = _
    rw [mulVec_mulVec, ← Matrix.mul_assoc]
    exact congrArg (fun x => (x * (v c).y.submatrix (⟨(), ·⟩) id) *ᵥ w) ((Matrix.map_mul (f := (up W.j).toRingHom)).symm.trans (congrArg W.lift ((R a p).one_mul_matrix ((v c).e ()))))
  have key (s : Finset β) : Close (s.card * (k a * δ)) (⨆ c ∈ s, Mx.img (replicateCol Unit (j <| x · c))) (⨆ c ∈ s, Mx.img (replicateCol Unit (j ∘ z c))) ∧
      ∃ (U : Set Site) (𝒵 : _), U.Countable ∧ W.IsStable U 𝒵 ∧ W.Matches (fun _ : Unit => (R a p).1.1) 𝒵 (⨆ c ∈ s, Mx.img (replicateCol Unit (j ∘ z c))) := by
    induction s using Finset.induction with
    | empty => exact ⟨by simp [Close, xs], ∅, fun _ => ⊥, by simp, by rintro _ _ _ _ _ rfl; exact funext fun _ => map_zero _, by simpa using Plane.Matches.bot⟩
    | insert c s n ih =>
      obtain ⟨⟨close, U, 𝒵, few, stable, m⟩, V, 𝒴, count, firm, same⟩ := And.intro ih ((v c).exists_stable (fun _ => (R a p).1.1) (plain c))
      simp only [Finset.iSup_insert, Finset.card_insert_of_notMem n, Nat.cast_succ, add_comm _ (1 : ℝ), one_add_mul]
      refine ⟨.sup ?_ close, V ∪ U, _, count.union few, fun u z c v _ m => ?_, (eq c ▸ same).sup m⟩
      · obtain ⟨u, e⟩ := (unit c).map j
        convert (close_columns (fun r => j (x r c * b c)) (j ∘ z c)).mono (s := k a * δ) ((Finset.sum_le_card_nsmul _ _ δ fun r _ => by
          simpa only [Function.comp, ← map_sub, norm_hom] using near c r).trans (by simp)) using 1
        refine le_antisymm ?_ ?_ <;> rintro _ ⟨w, rfl⟩
        exacts [⟨fun _ => u⁻¹ * w (), by ext; simp [mulVec, dotProduct, ← e, mul_assoc]⟩, ⟨fun _ => u * w (), by ext; simp [mulVec, dotProduct, e, mul_assoc]⟩]
      obtain ⟨x, a, y, b, rfl⟩ := Submodule.mem_sup.1 m
      exact Submodule.mem_sup.2 ⟨_, firm (c.mono Set.subset_union_left) x a, _, stable (c.mono Set.subset_union_right) y b, funext fun _ => (map_add ..).symm⟩
  specialize key .univ
  simp only [Finset.mem_univ, iSup_pos, Finset.card_univ, ← mul_assoc] at key
  refine ⟨_, ⟨⟨fun w m => Submodule.iSup_induction _ (motive := fun w => _ *ᵥ (w ⟨(), ·⟩) = (w ⟨(), ·⟩)) m (fun c w m => own c w (eq c ▸ m)) (mulVec_zero _)
    fun _ _ x y => (mulVec_add ..).trans congr($x + $y), β, ‹_›, .of (Function.swap z), img_columns _⟩, key.2⟩, img_columns (x.map j) ▸ key.1.mono lt.le⟩

theorem Holds.exists_sides (c : IsConvex (b - a).1) (e : Matrix α (Σ _ : Unit, Fin (k b)) (Up W.E)) (z : Matrix (Σ _ : Unit, Fin (k a)) β (Up W.E)) :
    ∃ (Φ : Up W.E →+* UltraPower B.E tripleUltrafilter) (x : Matrix α (Fin ((inner R).n b)) (UltraPower B.E tripleUltrafilter)) (y : Matrix (Fin ((inner R).n a)) β (UltraPower B.E tripleUltrafilter)),
      ∀ {t}, Joins a b t → x * ((inner R).act a b t).map A.ι * y = (e * step W R p q t * z).map Φ := by
  obtain ⟨Φ, comp⟩ := h.embeds
  refine ⟨Φ, (e.submatrix id (⟨(), ·⟩) * W.lift ((R b q).V.map 𝐞) :).map Φ, (W.lift ((R a p).U.map 𝐞) * z.submatrix (⟨(), ·⟩) id :).map Φ, fun {t} m => ?_⟩
  have : (R b q).V.map 𝐞 * (R a p).mat (R b q) t * (R a p).U.map 𝐞 = sec (R a p).1 (R b q).1 (QuaternionForms.move T.free t) := by
    simp only [Row.mat, ← Matrix.mul_assoc, rows_inv]
    rw [Matrix.mul_assoc, rows_inv, sec_eq _ _ (isFree_move m c), one_mat, mat_one]
  rw [ι_act R m, show ((R a p).mat (R b q) t).map N.Φ = (W.lift ((R a p).mat (R b q) t)).map Φ from Matrix.ext fun _ _ => (comp _).symm]
  trans (e.submatrix id (⟨(), ·⟩) * W.lift (sec (R a p).1 (R b q).1 (QuaternionForms.move T.free t)) * z.submatrix (⟨(), ·⟩) id).map Φ
  · refine .trans (b := (e.submatrix id (⟨(), ·⟩) * W.lift ((R b q).V.map 𝐞)).map Φ * (W.lift ((R a p).mat (R b q) t)).map Φ * (W.lift ((R a p).U.map 𝐞) * z.submatrix (⟨(), ·⟩) id).map Φ) rfl ?_
    simp only [← this, Plane.lift, show ⇑(up W.j) = (up W.j).toRingHom from rfl, Matrix.map_mul, Matrix.mul_assoc]
  congr 1; ext1; simp [mul_apply, Fintype.sum_sigma, Room.column]

set_option maxHeartbeats 800000 in
theorem IsReal.exists_trim (x : IsReal W R j p Z) (y : IsReal W R j q Z') (c : IsConvex (b - a).1) (few : V.Countable) : ∃ (S : Set Site) (s : _), S.Countable ∧ Joins a b s ∧ Lies Vᶜ s ∧
    letI X := Z ⊓ Z'.comap (Mx.lin (step W R p q s))
    IsReal W R j p X ∧ ∀ t, Joins a b t → Lies Sᶜ t → X.map (Mx.lin (step W R p q t)) ≤ Z.map (Mx.lin (step W R p q s)) ⊔ Z' := by
  classical
  obtain ⟨⟨fix, β, _, z, rfl⟩, U, 𝒵, count, stable, same⟩ := x; obtain ⟨⟨-, γ, _, w, rfl⟩, U', 𝒴, small, firm, equal⟩ := y
  obtain ⟨e, ker⟩ := exists_equations j w
  obtain ⟨Φ, left, right, mat⟩ := h.exists_sides (p := p) (q := q) c (e.map j) (z.map j)
  obtain ⟨S, s, sites, m, off, generic⟩ := (inner R).exists_generic' p q right left few
  have mem {v} : z.map j *ᵥ v ∈ (Mx.img (w.map j)).comap (Mx.lin (step W R p q s)) ↔ (e.map j * step W R p q s * z.map j) *ᵥ v = 0 := (ker _).trans (by simp [Matrix.mul_assoc])
  choose f val using h.mem m
  obtain ⟨i, inv⟩ := Inner.exists_inverse (e * of f * z)
  have eq : e.map j * step W R p q s * z.map j = (e * of f * z).map j := by rw [Matrix.map_mul, Matrix.map_mul]; congr 2; exact (Matrix.ext val).symm
  generalize e * of f * z = D at inv eq
  have right : D.map j * (1 - i * D).map j = 0 := by simp [← Matrix.map_mul, Matrix.mul_sub, ← Matrix.mul_assoc, inv]
  have keep {v} (o : D.map j *ᵥ v = 0) : (1 - i * D).map j *ᵥ v = v := by simp [Matrix.map_sub, sub_mulVec, ← mulVec_mulVec, o]
  rw [eq] at mem
  have bounded : IsBounded W R j p (Mx.img (z.map j) ⊓ (Mx.img (w.map j)).comap (Mx.lin (step W R p q s))) := by
    refine ⟨(fix · ·.1), β, ‹_›, z * (1 - i * D), ?_⟩
    rw [Matrix.map_mul, Mx.img_mul]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨⟨_, rfl⟩, mem.2 ((mulVec_mulVec ..).trans (by rw [right, zero_mulVec]))⟩
    rintro _ ⟨⟨v, rfl⟩, o⟩; exact ⟨v, ⟨v, keep (mem.1 o)⟩, rfl⟩
  have fresh := T.fresh_move (a := a + o) (b := b + o) few (by simpa using m.3) (by simpa using c) off
  refine ⟨S, s, sites, m, off, ⟨bounded, U ∪ U', fun v => 𝒵 v ⊓ (𝒴 v).comap (push L (fun _ _ => fresh.free.maps M) _), count.union small, fun u z c v x o =>
    ⟨stable (c.mono Set.subset_union_left) x o.1, by
      rw [SetLike.mem_coe, Submodule.mem_comap, Plane.isLinear (L := L) (fun _ _ : Unit => fresh) c x]; exact firm (c.mono Set.subset_union_right) _ o.2⟩, ?_⟩, ?_⟩
  · rw [step, Room.column_eq _ _ fun _ => fresh] at bounded ⊢
    refine same.inf _ equal h.clears _ fun ε pos => ?_
    obtain ⟨X, ⟨-, _, _, -, -, k⟩, x⟩ := bounded.exists_real h (half_pos pos)
    exact (k _ (half_pos pos)).imp fun _ y => ⟨by grw [relLength_triangle₂ _ X, x.1, y.1.1, add_halves], by grw [relLength_triangle₂ _ X, x.2, y.1.2, add_halves]⟩
  rintro t n l _ ⟨_, ⟨⟨v, rfl⟩, o⟩, rfl⟩
  have zero := generic t n l (((1 - i * D).map j).map Φ) (((1 - D * i).map j).map Φ)
  dsimp only at zero
  rw [mat m, mat n, eq] at zero
  simp only [← Matrix.map_mul (f := Φ), right] at zero
  replace zero := congr($(Matrix.map_injective (injective_hom Φ) ((zero (by simp) (by simp [← Matrix.map_mul, Matrix.sub_mul, inv])).trans (Matrix.map_zero _ Φ.map_zero).symm)) *ᵥ v)
  rw [← mulVec_mulVec, keep (mem.1 o), zero_mulVec] at zero
  refine Submodule.mem_sup.2 ⟨_, ⟨_, ⟨(i.map j * (e.map j * step W R p q t * z.map j)) *ᵥ v, rfl⟩, rfl⟩, _, (ker _).2 ?_, add_sub_cancel ..⟩
  simpa [Matrix.map_sub, ← eq, Matrix.sub_mul, sub_mulVec, mulVec_sub, Matrix.mul_assoc] using zero

theorem Sub.exists_trim (Z : Sub W R j) (p : IsConvex a.1) {γ : Type} {b : γ → Deg H} (q : ∀ i, IsConvex (b i).1) (s : Finset γ) (c : ∀ i ∈ s, IsConvex (b i - a).1) (pos : 0 < ε) :
    ∃ (X : _) (S : Set Site), S.Countable ∧ IsReal W R j p X ∧ Close ε (Z.row p) X ∧
      ∀ i ∈ s, ∃ Y, xs Y (Z.row (q i)) ≤ ε ∧ ∀ t, Joins a (b i) t → Lies Sᶜ t → X.map (Mx.lin (step W R p (q i) t)) ≤ Y := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ((Z.bounded p).exists_real h pos).imp fun _ k => ⟨∅, by simp, k.1, k.2, by simp⟩
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at c
    obtain ⟨⟨X, S, few, real, x, old⟩, ⟨X', good, y⟩, V, count, keeps⟩ := And.intro (ih c.2 (div_pos pos four_pos)) (And.intro ((Z.bounded (q i)).exists_real h (div_pos pos four_pos)) (Z.keeps p (q i) c.1))
    obtain ⟨U, t, small, m, off, real, all⟩ := real.exists_trim h good c.1 count
    have key : xs (X.map (Mx.lin (step W R p (q i) t))) X' ≤ ε / 4 + ε / 4 := by grw [relLength_triangle₂, (x.map _).2, relLength_mono₂ (keeps m off) le_rfl, y.1]
    refine ⟨_, S ∪ U, few.union small, real, ⟨?_, by grw [relLength_mono₂ inf_le_left le_rfl, x.2]; linarith⟩, (Finset.forall_mem_cons _ _).2
      ⟨⟨_, ?_, fun t m l => all t m (l.mono (by simp))⟩, fun i m => (old i m).imp fun _ k => ⟨by linarith [k.1], fun t m l => (Submodule.map_mono inf_le_left).trans (k.2 t m (l.mono (by simp)))⟩⟩⟩
    · grw [relLength_triangle₂ _ X, x.1, Products.relLength_inf_le₂, ← Products.relLength_map_left, key]; simp [xs]; linarith
    grw [relLength_triangle₂ _ X', Products.relLength_sup_self, key, y.2]; linarith

variable (pencils : W.HasPencils) (ample : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o))
include pencils ample

variable (T L) in
abbrev family (a o : Deg H) (N : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)) : T.Family L fun _ : Unit => a + o := fun _ => (N _).comap (.proj ())

set_option maxHeartbeats 800000 in
theorem nears_span {𝒵 : T.Family L fun _ : Unit => a + o} {z : Matrix _ β (Up W.E)} (stable : W.IsStable V 𝒵) (same : W.Matches (fun _ : Unit => (R a p).1.1) 𝒵 (Mx.img z)) :
    ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, ∀ (count : U.Countable) ⦃b⦄ (q : IsConvex b.1), T.Above a b → ∀ 𝒩 ∈ Set.Icc ((T.room count).span 𝒵) (T.generic ((T.room count).span 𝒵)),
    ∀ ε > 0, W.Nears (fun _ => (R b q).1.1) (family T L b o 𝒩) (⨆ t : {t : I → Y.Ring // Joins a b t ∧ Lies Uᶜ t}, (Mx.img z).map (Mx.lin (step W R p q t))) ε := by
  obtain ⟨V, few, on⟩ := exists_lies fun r c => z r c
  refine ⟨_, few.preimage T.free.injective, fun U le count b q above 𝒩 between ε pos => ?_⟩
  have one : (T.room count).Fresh (b + o) (b + o) 1 := Room.fresh_one le_rfl (by simp)
  have t := (pencils.grows h.clears count same stable (by
    rintro c off _ ⟨y, rfl⟩
    exact ⟨c • y, funext fun r => (Finset.sum_congr rfl fun i _ =>
      (((on.apply r).apply i).apart off (Set.disjoint_image_right.2 (disjoint_compl_right.mono_left le))).commute.left_comm _).trans (Finset.mul_sum ..).symm⟩)
    (ι := Unit) (fun _ : Unit => (R b q).1) (fun _ _ => one) (fun _ => ⟨by simpa only [NearSectionPair.Above, add_sub_add_right_eq_sub] using above, ample b q⟩)
      fun _ => ⟨ample b q, by simpa only [add_sub_add_right_eq_sub] using above.isConvex⟩).diag
  have hull : Room.hull (ι := Unit) (R a p).1.1 (fun _ : Unit => (R b q).1.1) (Mx.img z) (fun _ _ => one) =
      ⨆ t : {t : I → Y.Ring // Joins a b t ∧ Lies Uᶜ t}, (Mx.img z).map (Mx.lin (step W R p q t)) := by
    have e {s} (f : (T.room count).Fresh (a + o) (b + o) (QuaternionForms.move T.free s)) : step W R p q s = W.lift (pushMat (fun _ : Unit => (R a p).1.1) (fun _ : Unit => (R b q).1.1)
        fun _ _ => (one.mul f).free.maps M) := by
      rw [← Room.column_eq (R a p).1 (fun _ : Unit => (R b q).1) fun _ => one.mul f, one_mul]
    refine le_antisymm (iSup_le fun ⟨⟨_, s⟩, f⟩ => ?_) (iSup_le fun ⟨s, m, l⟩ => ?_)
    · obtain ⟨s, l, rfl⟩ := exists_unmoved (J := T.free) (compl_compl (T.free '' Uᶜ) ▸ f.lies :)
      obtain ⟨g, k⟩ := exists_move_eq T.free s
      exact le_iSup_of_le ⟨s, ⟨p, q, fun i => by simpa [k] using Y.hasSwaps.copy g⁻¹ (f.sec i)⟩, l⟩ (by rw [e f])
    have f := T.fresh_move (a := a + o) (b := b + o) count (by simpa using m.3) (by simpa using above.isConvex) l
    exact le_iSup_of_le ⟨((), QuaternionForms.move T.free s), f⟩ (by rw [e f])
  rw [← hull]
  obtain ⟨E, lt⟩ := exists_finite _ (sub_lt_self (mass (Room.hull (ι := Unit) (R a p).1.1 (fun _ : Unit => (R b q).1.1) (Mx.img z) fun _ _ => one)) (div_pos pos four_pos))
  have m := Room.matches_iSup (fun _ : Unit => (R b q).1.1) same (fun (s : {s : Unit × _ // (T.room count).Fresh (a + o) (b + o) s.2}) _ _ => (one.mul s.2).free.maps M) E
  have close {K V : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V] {A B : Submodule Kᵐᵒᵖ V} {r} (p : 0 ≤ r) (l : B ≤ A) (k : mass A - mass B ≤ r) : Close r A B := by
    have : xs B A = 0 := by rw [relLength_eq_mass_sup_sub, sup_eq_right.2 l, sub_self]
    exact .of_mass (this.trans_le p) (by linarith)
  refine ⟨_, _, m, close pos.le (iSup_le fun i => le_iSup_of_le i.1 le_rfl) (by linarith), ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually ((t.sub (tendsto_diag (m.tendsto h.clears) 1)).eventually_le_const (sub_lt_comm.1 lt)), eventually_ge_atTop 1] with n l big
  refine close (by positivity) (iSup_le ?_) ?_
  · rintro ⟨⟨⟨_, s⟩, f⟩, _⟩ _ ⟨x, m, rfl⟩
    rw [Submodule.mem_comap, LinearMap.proj_apply, push_apply, Fintype.sum_unique, (one.mul f).lim]
    exact between.1 _ (Room.mem_span (v := (n, n)) (by simp [Prod.le_def]) ((one.mul f).add _) m)
  rw [← sub_div, div_le_iff₀ (by positivity), show (((n + 1 : ℕ) : ℝ), ((n + 1 : ℕ) : ℝ)) = ((n : ℝ), (n : ℝ)) + 1 by ext <;> simp, add_sub_cancel_right] at l
  refine le_trans (sub_le_sub_right (mass_mono ?_) _) (l.trans ?_)
  · refine fun x m => ⟨x, fun _ _ => between.2 _ m, funext fun _ => ?_⟩
    rw [push_apply, Fintype.sum_unique, one.lim, map_one, Free.act_one]
  grw [show n + 1 ≤ 2 * n by omega]; push_cast; linarith only

theorem IsReal.exists_span (x : IsReal W R j p Z) : ∃ (U₀ : Set Site) (𝒵 : T.Family L fun _ : Unit => a + o), U₀.Countable ∧ ∀ U ⊇ U₀, ∀ (count : U.Countable) ⦃b⦄ (q : IsConvex b.1), T.Above a b →
    ∀ ε > 0, W.Nears (fun _ => (R b q).1.1) (family T L b o ((T.room count).span 𝒵)) (⨆ t : {t : I → Y.Ring // Joins a b t ∧ Lies Uᶜ t}, Z.map (Mx.lin (step W R p q t))) ε := by
  obtain ⟨⟨-, β, _, z, rfl⟩, _, 𝒵, -, stable, same⟩ := x
  exact (nears_span h pencils ample stable same).imp fun _ k => ⟨𝒵, k.1, fun U le count b q above => k.2 U le count q above _ ⟨le_rfl, le_generic ((T.room count).preserves_scalar 𝒵)⟩⟩

variable {g : Deg H} (cg : IsConvex g.1)

def Sub.IsSteady (Z : Sub W R j) : Prop := ∃ δ > (0 : ℝ), IsConvex (g - T.deg (δ, δ)).1 ∧ ∀ (t : ℕ) (p : IsConvex (t • g - T.deg (δ, δ)).1),
  xs (Z.row (many cg t)) ((Z.row p).map (Mx.lin (step W R p (many cg t) 1))) = 0

set_option maxHeartbeats 800000 in
theorem Sub.IsSteady.exists_true {Z : Sub W R j} (steady : Z.IsSteady cg) (low : ∀ v, ∀ t > 0, Y.all.sec ↑(T.deg v - t • g) = ⊥) (n : ℕ) (pos : 0 < ε) :
    ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, ∀ count : U.Countable, ∃ V, (∀ ⦃a b s⦄, (T.room count).Fresh a b s → Preserves (L := L) V (b - a) (Y.seq s)) ∧
      ∀ t ∈ Finset.Icc 1 n, W.Nears (fun _ => (R _ (many cg t)).1.1) (family T L (t • g) o V) (Z.row (many cg t)) ε := by
  obtain ⟨⟨δ, δ0, start, onto⟩, η, η0, lt⟩ := And.intro steady (exists_pos_mul_lt pos (2 * n + 1))
  have later {i t : ℕ} (l : i ≤ t) : T.Above (i • g - T.deg (δ, δ)) (t • g) := ((eventually_le_nhds δ0).prod_nhds (eventually_le_nhds δ0)).mono fun v k => by
    convert (many cg (t - i)).add (T.isConvex (sub_nonneg.2 (show v ≤ (δ, δ) from k))) using 1
    exact congrArg Subtype.val (by rw [map_sub, sub_nsmul _ l]; abel : _ = (t - i) • g + T.deg ((δ, δ) - v))
  have row (i : ℕ) : IsConvex ((i + 1) • g - T.deg (δ, δ)).1 := by rw [succ_nsmul, add_sub_assoc]; exact (many cg i).add start
  choose X S few real close kept using fun i => Z.exists_trim h (row i) (many cg) (.Icc (i + 1) n) (fun t m => (later (Finset.mem_Icc.1 m).1).isConvex) η0
  choose V 𝒵 small nears using fun i => (real i).exists_span h pencils ample
  refine ⟨⋃ i, S i ∪ V i, Set.countable_iUnion fun i => (few i).union (small i), fun U le count => ⟨⨆ i ∈ Finset.range n, (T.room count).span (𝒵 i), fun a b s f => ⟨f.wide, fun a b e => by
    simpa only [iSup_apply] using iSup₂_le fun i m => ((f.preserves (𝒵 i)).2 e).trans (Submodule.comap_mono (le_iSup₂_of_le i m le_rfl))⟩, fun t m => ?_⟩⟩
  simp only [Set.iUnion_subset_iff, Set.union_subset_iff, Finset.mem_Icc] at le m
  have null (i) (l : t ≤ i) (v) : (T.room count).span (𝒵 i) (t • g + o + T.deg v) = ⊥ := le_bot_iff.1 <| closure_le saturated_bot <| iSup_le fun ⟨⟨w, s⟩, _, f⟩ => by
    obtain rfl : s = 0 := funext fun q => (low (v - (w + 1) + (δ, δ)) (i + 1 - t) (by omega)).le (by
      convert f.sec q using 3; simp only [map_add, map_sub, sub_nsmul _ (l.trans i.le_succ)]; abel)
    rintro _ ⟨x, -, rfl⟩; have z (g : Deg H) : Y.wide.of g 0 = 0 := by simpa using Y.wide.of_add (g := g) (zero_mem _) (zero_mem _)
    dsimp only; rw [LinearMap.comp_apply, map_zero, Free.act, z, AddMonoidHom.map_zero]; rfl
  have eq : family T L (t • g) o (⨆ i ∈ Finset.range n, (T.room count).span (𝒵 i)) = (Finset.range t).sup fun i => family T L (t • g) o ((T.room count).span (𝒵 i)) := funext fun v => by
    simp only [family, Finset.sup_eq_iSup, iSup_apply]
    refine .trans (congrArg _ (le_antisymm (iSup₂_le fun i _ => (lt_or_ge i t).elim (fun l => le_iSup₂_of_le i (Finset.mem_range.2 l) le_rfl) fun l => (null i l _).trans_le bot_le)
      (biSup_mono (Finset.range_mono m.2)))) (by simp only [comap_unit_iSup])
  rw [eq]
  refine ((Plane.Nears.sum fun i k => nears i U (le i).2 count _ (later (Finset.mem_range.1 k)) η η0).close (δ := (n + 1) * η) ⟨?_, ?_⟩).mono (by grw [Finset.card_range, m.2]; linarith)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 m.1
    refine (relLength_mono₂ le_rfl (Finset.le_sup_of_le (Finset.self_mem_range_succ i) (le_iSup_of_le ⟨1, ⟨row i, many cg _, fun _ => Y.all.one (by
      rw [sub_sub_cancel]; exact T.nonneg ⟨δ0.le, δ0.le⟩)⟩, .of_fixed smul_one⟩ le_rfl))).trans ?_
    grw [relLength_triangle₂, onto _ (row i), ((close i).map _).1]; linarith [mul_nonneg n.cast_nonneg η0.le]
  refine (xs_sup_le_card_mul fun i k => ?_).trans (by grw [Finset.card_range, m.2]; linarith : (Finset.range t).card * η ≤ _)
  obtain ⟨Y, l, k⟩ := kept i t (Finset.mem_Icc.2 ⟨Finset.mem_range.1 k, m.2⟩)
  exact (relLength_mono₂ (iSup_le fun s => k _ s.2.1 (s.2.2.mono (Set.compl_subset_compl.2 (le i).1))) le_rfl).trans l

end Yoneda.Sites
end FormsAsCovers.Summit.Prime
