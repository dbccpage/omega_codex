"""
--- yaml
title: yoneda_embedding
file_name: yoneda_embedding.py
file_location: ~/anomalon/anomalon_kernel/.canon/
status: Crystallized
invariance_level: Tier 5
logic_system: Category Theory / Representation Learning
substrate: Python
content_hash: 8d1b2d2d4f68dae27e76a86a80be2ad553866f72757a6110a95d89f78b09db4e
version: 1
---
"""

from typing import Any, Dict, List, Set, Tuple

import numpy as np


class FiniteCategory:
    """A small category defined by objects and hom-sets."""

    def __init__(self, objects: List[Any], hom_sets: Dict[Tuple[Any, Any], Set[str]]):
        """
        Args:
            objects: List of object identifiers.
            hom_sets: Mapping (source, target) -> Set of morphism names.
        """
        self.objects = objects
        self.hom_sets = hom_sets

        # Ensure self-loops (identities) exist for all objects
        for obj in self.objects:
            if (obj, obj) not in self.hom_sets or not self.hom_sets[(obj, obj)]:
                 # Creating synthetic identity if missing for the sake of the embedding logic
                 # In a strict implementation we would raise an error.
                 if (obj, obj) not in self.hom_sets:
                     self.hom_sets[(obj, obj)] = {f"id_{obj}"}
                 else:
                     self.hom_sets[(obj, obj)].add(f"id_{obj}")

    def get_hom(self, source: Any, target: Any) -> Set[str]:
        return self.hom_sets.get((source, target), set())

class YonedaEmbedding:
    """
    Implements the Yoneda Embedding for a Finite Category.

    Y: C -> Set^(C^op)

    For a finite category C, we can approximate the functor category Set^(C^op)
    as a vector space R^|Ob(C)|, where each dimension corresponds to an object A in C.

    The embedding of X, Y(X), is the representable functor Hom(-, X).
    In this vector approximation: Y(X)_A = |Hom(A, X)|.
    """

    def __init__(self, category: FiniteCategory):
        self.category = category
        self.objects = sorted(list(category.objects)) # deterministic order
        self.dim = len(self.objects)
        self.obj_to_idx = {obj: i for i, obj in enumerate(self.objects)}

    def embed(self, target_obj: Any) -> np.ndarray:
        """
        Computes the Yoneda vector for target_obj.

        Vector v where v[i] = |Hom(objects[i], target_obj)|.
        This represents "how object[i] sees target_obj".
        """
        if target_obj not in self.obj_to_idx:
            raise ValueError(f"Object {target_obj} not in category")

        vector = np.zeros(self.dim)
        for i, source_obj in enumerate(self.objects):
            hom_set = self.category.get_hom(source_obj, target_obj)
            vector[i] = len(hom_set)

        return vector

    def embedding_distance(self, obj_a: Any, obj_b: Any, metric: str = 'cosine') -> float:
        """
        Calculates the distance between the Yoneda embeddings of two objects.

        If the Yoneda Lemma holds structure, objects with similar "contexts" (incoming morphisms)
        should be close in this embedding space.
        """
        vec_a = self.embed(obj_a)
        vec_b = self.embed(obj_b)

        if metric == 'cosine':
            # Cosine distance = 1 - cosine_similarity
            # Handle zero vectors
            norm_a = np.linalg.norm(vec_a)
            norm_b = np.linalg.norm(vec_b)
            if norm_a == 0 or norm_b == 0:
                return 1.0 # Max distance if orthogonal/zero
            return 1.0 - (np.dot(vec_a, vec_b) / (norm_a * norm_b))
        elif metric == 'euclidean':
            return np.linalg.norm(vec_a - vec_b)
        else:
            raise ValueError(f"Unknown metric: {metric}")
