import Gln.GaussianModel.Varieties.Heart.StabilityCondition.Excess
import Gln.GaussianModel.Varieties.Jets.SplitComplex

noncomputable section
namespace GaussianVarieties.Heart
open GaussianCohomology Submodule Marked Jets Finset RamanujanBound
variable {R V W σ : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [LinearOrder σ] {P : Axial σ R V} {Q : Axial σ R W} {g : ℤ}

theorem kos_comm {x y} {f : V →+ W} (h : ∀ j v, f (x j v) = y j (f v)) (c : Finset σ → V) : f ∘ kos (Λ := R) x c = kos (Λ := R) y (f ∘ c) := by
  ext; simp [kos_apply, h]

theorem kos_rows {x : σ → Module.End R V} {A B : Submodule R V} (h : ∀ j, ∀ v ∈ A, x j v ∈ B) {c} (m : c ∈ rows _ A) : kos x c ∈ rows _ B := fun T _ => by
  rw [kos_apply]; exact sum_mem fun j _ => zsmul_mem (h j _ (m _ trivial)) _

def Exact (P : Axial σ R V) (g : ℤ) : Prop := rows _ (P.deg (g + 1)) ⊓ (kos P.axis).ker ≤ (rows _ (P.deg g)).map (kos P.axis)

theorem Exact.ker {f : V →ₗ[R] W} (h : P.Hom Q 0 f) (p : Exact P (g + 1)) (q : Exact Q g) (onto : Q.deg g ≤ (P.deg g).map f) : Exact h.ker (g + 1) := by
  have comm := kos_comm (f := f.toAddMonoidHom) h.comm
  rintro c ⟨m, z⟩
  obtain ⟨w, n, rfl⟩ := p ⟨fun T t => (m T t).1, z⟩
  obtain ⟨u, k, e⟩ := q (x := f ∘ w) ⟨fun T t => by simpa using h.mem (n T t), (comm w).symm.trans (funext fun T => (m T trivial).2)⟩
  choose v l z using fun T => onto (k T trivial)
  refine ⟨w - kos P.axis v, fun T t => ⟨sub_mem (n T t) (kos_rows (fun j _ => P.axis_mem j) (fun T _ => l T) T t), ?_⟩, show kos P.axis _ = _ by simp [kos_kos P.comm]⟩
  exact (map_sub ..).trans (sub_eq_zero.2 (congrFun (((comm v).trans (congrArg _ (funext z))).trans e).symm T))

variable [Fintype σ]

theorem Exact.generated (h : Exact P g) : P.deg (g + 1) ≤ ⨆ j, (P.deg g).map (P.axis j) := fun v m => by
  obtain ⟨w, n, e⟩ := h (x := Pi.single univ v) ⟨fun T _ => by by_cases e : T = univ <;> simp [e, m], funext fun T => by
    rw [kos_apply]; exact sum_eq_zero fun j _ => by rw [Pi.single_eq_of_ne fun e => by simpa using congr(j ∈ $e)]; simp⟩
  rw [show v = kos P.axis w univ by simp [e], kos_apply]
  exact sum_mem fun j _ => zsmul_mem (mem_iSup_of_mem j (Submodule.mem_map_of_mem (n _ trivial))) _

variable [Norm R] [Neumann R] (x : σ → Module.End R V) (U B : ℤ → Submodule R V)

def kosRank (g : ℤ) : ℝ := exc ((rows _ (U g)).map (kos x)) (rows _ (B (g + 1)))

def kosHom (g : ℤ) : ℝ := Fintype.card (Finset σ) * exc (U (g + 1)) (B (g + 1)) - kosRank x U B (g + 1) - kosRank x U B g

def total (a : ℤ) : ℝ := ∑ T : Finset σ, exc (U (a + #T)) (B (a + #T)) - 2 * exc ((Submodule.pi .univ fun T => U (a + #T)).map (kos x)) (.pi .univ fun T => B (a + #T))

variable {x U B}

theorem kos_chains (h : ∀ j g, ∀ v ∈ B g, x j v ∈ B (g + 1)) {c} (m : c ∈ Submodule.pi .univ fun T => B (g + #T)) : kos x c ∈ Submodule.pi .univ fun T => B (g + #T) := fun T _ => by
  rw [kos_apply]
  exact sum_mem fun j k => zsmul_mem (by simpa [← card_erase_add_one k, add_assoc] using h j _ _ (m (T.erase j) trivial)) _

variable [∀ g, FinDim R (P.deg g)]

theorem kosHom_eq (h : ∀ j g, ∀ v ∈ B g, P.axis j v ∈ B (g + 1)) : kosHom P.axis P.deg B g =
    exc (rows _ (P.deg (g + 1)) ⊓ (rows _ (B (g + 1 + 1))).comap (kos P.axis)) (rows _ (B (g + 1)) ⊔ (rows _ (P.deg g)).map (kos P.axis)) := by
  rw [kosHom, ← excess_pi₂]
  exact excess_homology (map_le_iff_le_comap.2 fun _ m => ⟨kos_rows (fun j _ => P.axis_mem j) m, kos_kos P.comm _⟩) fun _ => kos_rows (h · _)

theorem total_le (h : ∀ j g, ∀ v ∈ B g, P.axis j v ∈ B (g + 1)) (a) : total P.axis P.deg B a ≤ ∑ p : Fin (Fintype.card σ + 1), kosHom P.axis P.deg B (a + p.1 - 1) := by
  let π (p : ℕ) : Module.End R (Finset σ → V) := .pi fun T => if #T = p then .proj T else 0
  have val (p c T) : π p c T = if #T = p then c T else 0 := by simp [π, DFunLike.ite_apply]
  have comm (p c T) : kos P.axis (π p c) T = if #T = p + 1 then kos P.axis c T else 0 := by
    rw [kos_apply, kos_apply, ite_sum_zero]
    exact sum_congr rfl fun j k => by simp only [val, ← card_erase_add_one k, add_left_inj]; split <;> simp
  simp only [kosHom_eq h, sub_add_cancel]
  rw [total, ← exc_pi_univ_eq_sum, two_mul, ← sub_sub,
    excess_homology (map_le_iff_le_comap.2 fun _ m => ⟨kos_chains (fun j _ _ => P.axis_mem j) m, kos_kos P.comm _⟩) fun _ => kos_chains h]
  refine ((excess_mono₄ ?_ le_rfl).trans (exc_iSup_le₂ fun p : Fin (Fintype.card σ + 1) =>
    (rows _ (P.deg (a + p.1)) ⊓ (rows _ (B (a + p.1 + 1))).comap (kos P.axis)).map (π p))).trans (sum_le_sum fun p _ => (excess_mono₄ le_rfl ?_).trans excess_map_le₄)
  · intro c m
    rw [show c = ∑ p : Fin (Fintype.card σ + 1), π p (π p c) by
      ext T; rw [Finset.sum_apply, sum_eq_single ⟨#T, Nat.lt_succ_of_le T.card_le_univ⟩] <;> simp +contextual [val, Fin.ext_iff, eq_comm]]
    refine sum_mem fun p _ => mem_iSup_of_mem p (Submodule.mem_map_of_mem ⟨fun T t => ?_, fun T t => ?_⟩)
    · rw [val]; split_ifs with e; exacts [e ▸ m.1 T t, zero_mem _]
    · rw [comm]; split_ifs with e; exacts [by simpa [e, add_assoc] using m.2 T t, zero_mem _]
  refine map_le_iff_le_comap.2 (sup_le (fun c m => mem_sup_left fun T t => ?_) (map_le_iff_le_comap.2 fun c m => mem_sup_right ?_))
  · rw [val]; split_ifs with e; exacts [by simpa [e] using m T t, zero_mem _]
  obtain ⟨_ | p, _⟩ := p
  · exact ⟨0, zero_mem _, funext fun T => by simp +contextual [val, kos_apply]⟩
  refine ⟨π p c, fun T t => ?_, funext fun T => by rw [comm, val]⟩
  rw [val]; split_ifs with e; exacts [by simpa [e, ← add_assoc] using m T t, zero_mem _]

theorem kosHom_bot : kosHom P.axis P.deg ⊥ g = exc (rows _ (P.deg (g + 1)) ⊓ (kos P.axis).ker) ((rows _ (P.deg g)).map (kos P.axis)) := by
  rw [kosHom_eq (by simp)]; simp

theorem defect_eq_total (a) : P.defect a = total P.axis P.deg ⊥ a := by
  simp only [total, Pi.bot_apply, pi_univ_bot, excess_bot_eq_realDim]
  rw [← rdim_submodule_pi_eq_sum]; rfl

theorem defect_le_zero {a} (h : ∀ g ≥ a - 1, Exact P g) : P.defect a ≤ 0 := by
  grw [defect_eq_total, total_le (by simp)]
  exact sum_nonpos fun p _ => (kosHom_bot.trans (excess_eq_zero_of_le₂ (h _ (by omega)))).le

end GaussianVarieties.Heart
